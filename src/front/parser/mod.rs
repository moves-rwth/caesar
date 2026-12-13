//! The parser takes a string and creates an AST from it.

pub(crate) mod parser_util;
mod precedence_update;

use std::sync::LazyLock;

use ariadne::ReportKind;
use clap::ValueEnum;
use regex::Regex;
use tracing::instrument;

use crate::ast::{Block, DeclKind, Diagnostic, FileId, Label, Span, SpanVariant, StoredFile};

lalrpop_util::lalrpop_mod!(
    #[cfg_attr(rustfmt, rustfmt_skip)]
    grammar,
    "/grammar.rs"
);

type GrammarParseError<'input> =
    lalrpop_util::ParseError<usize, grammar::Token<'input>, &'static str>;

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum ParserMode {
    New,
    Old,
    #[default]
    Both,
}

#[derive(Debug)]
pub enum ParseError {
    UnterminatedBlockComment { span: Span },
    Syntax(Diagnostic),
    ChangedPrecedence(Box<precedence_update::ExprMismatch>),
}

impl ParseError {
    fn from_lalrpop_parse_error(file_id: FileId, source: &str, err: GrammarParseError<'_>) -> Self {
        use lalrpop_util::ParseError::*;

        let span = |start, end| parser_util::span(file_id, start, end);
        Self::Syntax(match err {
            InvalidToken { location } => {
                let character = source[location..].chars().next().unwrap();
                let span = span(location, location + character.len_utf8());
                Diagnostic::new(ReportKind::Error, span)
                    .with_message(format!("Invalid character {character:?}"))
                    .with_label(Label::new(span).with_message("not a HeyVL token"))
            }
            UnrecognizedEof { location, expected } => {
                unexpected(span(location, location), "end of file", &expected)
            }
            UnrecognizedToken {
                token: (start, token, end),
                expected,
            } => unexpected(span(start, end), &format!("{:?}", token.1), &expected),
            ExtraToken {
                token: (start, token, end),
            } => unexpected(span(start, end), &format!("{:?}", token.1), &[]),
            User { .. } => unreachable!(),
        })
    }

    pub fn diagnostic(self) -> Diagnostic {
        match self {
            ParseError::Syntax(diagnostic) => diagnostic,
            ParseError::UnterminatedBlockComment { span } => {
                Diagnostic::new(ReportKind::Error, span)
                    .with_message("Unterminated block comment")
                    .with_label(Label::new(span).with_message("missing `*/` for this comment"))
            }
            ParseError::ChangedPrecedence(data) => Diagnostic::new(
                ReportKind::Error,
                data.subexpr.span,
            )
            .with_message("Expression is ambiguous after Caesar 4.0 parser changes")
            .with_label(
                Label::new(data.subexpr.span)
                    .with_message("add explicit parentheses to disambiguate"),
            )
            .with_note(format!(
                "Old parser: {}\nNew parser: {}\nAdd parentheses to keep the intended meaning.",
                strip_outer_parens_once(&data.subexpr.old_expr),
                strip_outer_parens_once(&data.subexpr.new_expr)
            )),
        }
    }
}

/// Parse a source code file into a list of declarations.
#[instrument(skip(source))]
pub fn parse_decls(file_id: FileId, source: &str) -> Result<Vec<DeclKind>, ParseError> {
    parse_decls_with_mode(file_id, source, ParserMode::Both)
}

pub fn parse_decls_with_mode(
    file_id: FileId,
    source: &str,
    parser_mode: ParserMode,
) -> Result<Vec<DeclKind>, ParseError> {
    let clean_source = remove_comments(file_id, source)?;
    parse_by_mode(
        parser_mode,
        || parse_new_decls(file_id, &clean_source),
        || precedence_update::parse_old_decls(file_id, &clean_source),
        |decls| precedence_update::decls_mismatch(file_id, &clean_source, decls),
    )
}

/// Parse a source code file into a block of HeyVL statements.
#[instrument]
pub fn parse_raw(file_id: FileId, source: &str) -> Result<Block, ParseError> {
    parse_raw_with_mode(file_id, source, ParserMode::Both)
}

pub fn parse_raw_with_mode(
    file_id: FileId,
    source: &str,
    parser_mode: ParserMode,
) -> Result<Block, ParseError> {
    let clean_source = remove_comments(file_id, source)?;
    parse_by_mode(
        parser_mode,
        || parse_new_raw(file_id, &clean_source),
        || precedence_update::parse_old_block(file_id, &clean_source),
        |block| precedence_update::block_mismatch(file_id, &clean_source, block),
    )
}

/// Parse an expression. This function DOES NOT handle comments!
#[cfg(test)]
pub fn parse_expr(file_id: FileId, source: &str) -> Result<crate::ast::Expr, ParseError> {
    parse_expr_with_mode(file_id, source, ParserMode::Both)
}

/// Parse an expression with a specific parser mode. This function DOES NOT
/// handle comments!
#[cfg(test)]
pub fn parse_expr_with_mode(
    file_id: FileId,
    source: &str,
    parser_mode: ParserMode,
) -> Result<crate::ast::Expr, ParseError> {
    parse_by_mode(
        parser_mode,
        || parse_new_expr(file_id, source),
        || precedence_update::parse_old_expr(file_id, source),
        |expr| precedence_update::expr_mismatch(file_id, source, expr),
    )
}

/// Parse a single literal. This function DOES NOT handle comments!
#[instrument]
pub fn parse_bare_decl(file: &StoredFile) -> Result<DeclKind, ParseError> {
    parse_bare_decl_with_mode(file, ParserMode::Both)
}

/// Parse a single declaration with a specific parser mode. This function DOES
/// NOT handle comments!
#[instrument]
pub fn parse_bare_decl_with_mode(
    file: &StoredFile,
    parser_mode: ParserMode,
) -> Result<DeclKind, ParseError> {
    parse_by_mode(
        parser_mode,
        || parse_new_decl(file.id, &file.source),
        || precedence_update::parse_old_decl(file.id, &file.source),
        |decl| precedence_update::decl_mismatch(file.id, &file.source, decl),
    )
}

fn parse_by_mode<T>(
    parser_mode: ParserMode,
    parse_new: impl FnOnce() -> Result<T, ParseError>,
    parse_old: impl FnOnce() -> Result<T, ParseError>,
    changed_precedence: impl FnOnce(&T) -> Option<precedence_update::ExprMismatch>,
) -> Result<T, ParseError> {
    match parser_mode {
        ParserMode::New => parse_new(),
        ParserMode::Old => parse_old(),
        ParserMode::Both => {
            let parsed = parse_new()?;
            if let Some(mismatch) = changed_precedence(&parsed) {
                return Err(ParseError::ChangedPrecedence(Box::new(mismatch)));
            }
            Ok(parsed)
        }
    }
}

fn parse_new_decls(file_id: FileId, source: &str) -> Result<Vec<DeclKind>, ParseError> {
    grammar::DeclsParser::new()
        .parse(file_id, source)
        .map_err(|err| ParseError::from_lalrpop_parse_error(file_id, source, err))
}

fn parse_new_raw(file_id: FileId, source: &str) -> Result<Block, ParseError> {
    grammar::SpannedStmtsParser::new()
        .parse(file_id, source)
        .map_err(|err| ParseError::from_lalrpop_parse_error(file_id, source, err))
}

#[cfg(test)]
fn parse_new_expr(file_id: FileId, source: &str) -> Result<crate::ast::Expr, ParseError> {
    grammar::ExprParser::new()
        .parse(file_id, source)
        .map_err(|err| ParseError::from_lalrpop_parse_error(file_id, source, err))
}

fn parse_new_decl(file_id: FileId, source: &str) -> Result<DeclKind, ParseError> {
    grammar::DeclParser::new()
        .parse(file_id, source)
        .map_err(|err| ParseError::from_lalrpop_parse_error(file_id, source, err))
}

/// Mask comments with spaces so both grammars see the original byte offsets.
/// The built-in lexer can skip regular patterns, but block comments can nest.
fn remove_comments(file_id: FileId, source: &str) -> Result<String, ParseError> {
    static COMMENT_OR_STRING: LazyLock<Regex> =
        LazyLock::new(|| Regex::new(r#""[^"]*"?|//[^\r\n]*|/\*"#).unwrap());
    static BLOCK_DELIMITER: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"/\*|\*/").unwrap());

    let mut bytes = source.as_bytes().to_vec();
    let mut pos = 0;
    while let Some(token) = COMMENT_OR_STRING.find_at(source, pos) {
        pos = token.end();
        if token.as_str().starts_with('"') {
            continue;
        }
        if token.as_str() == "/*" {
            let mut depth = 1;
            while depth > 0 {
                let Some(delimiter) = BLOCK_DELIMITER.find_at(source, pos) else {
                    return Err(ParseError::UnterminatedBlockComment {
                        span: Span::new(file_id, token.start(), token.end(), SpanVariant::Parser),
                    });
                };
                depth += if delimiter.as_str() == "/*" { 1 } else { -1 };
                pos = delimiter.end();
            }
        }
        bytes[token.start()..pos].fill(b' ');
    }
    Ok(String::from_utf8(bytes).unwrap())
}

fn unexpected(span: Span, found: &str, expected: &[String]) -> Diagnostic {
    let mut names: Vec<_> = expected.iter().map(String::as_str).collect();

    // summarize expression and statement starters but keep alternatives like a closing delimiter
    if names.contains(&"integer") {
        names.retain(|s| matches!(s.trim_matches('"'), ")" | "+" | "⊓" | "⊔"));
        names.insert(0, "an expression");
    } else if names.contains(&"\"assert\"") {
        names.retain(|s| matches!(s.trim_matches('"'), "}" | ";" | "=" | "else"));
        names.insert(0, "a statement");
    } else if names.contains(&"\"[]\"") {
        names = vec!["a type"];
    } else if let Some(name) = names.iter_mut().find(|s| **s == "identifier") {
        *name = "an identifier";
    }

    let message = match names.as_slice() {
        [] => "Unexpected token".to_owned(),
        [only] => format!("Expected {only}"),
        [first, second] => format!("Expected {first} or {second}"),
        [others @ .., last] => format!("Expected {}, or {last}", others.join(", ")),
    };
    Diagnostic::new(ReportKind::Error, span)
        .with_message(message)
        .with_label(Label::new(span).with_message(format!("found {found}")))
}

/// Formatting hack for precedence diagnostics: drop one outer `( … )` pair
/// if present, to reduce visual noise in the note output.
fn strip_outer_parens_once(expr: &str) -> &str {
    if expr.len() >= 2 && expr.starts_with('(') && expr.ends_with(')') {
        &expr[1..expr.len() - 1]
    } else {
        expr
    }
}

#[cfg(test)]
mod test {
    use lsp_types::{Position, Range, VersionedTextDocumentIdentifier};

    use crate::{
        ast::{FileId, Files, SourceFilePath},
        front::parser::ParseError,
        pretty::pretty_string,
    };

    use super::{ParserMode, parse_expr_with_mode, parse_raw};

    #[test]
    fn test_remove_comments() {
        let remove_comments = |source| super::remove_comments(FileId::DUMMY, source).unwrap();
        assert_eq!(remove_comments("/* /* */ */"), "           ");
        assert_eq!(remove_comments("// /* */ */"), "           ");
        assert_eq!(remove_comments("/* */ //"), "        ");

        assert_eq!(remove_comments("test //   \ntest"), "test      \ntest");
        let quoted = r#""https://example/*""#;
        assert_eq!(remove_comments(quoted), quoted);
        assert!(matches!(
            parse_raw(FileId::DUMMY, "assert 1 /* /* nested */"),
            Err(ParseError::UnterminatedBlockComment { .. })
        ));
    }

    #[test]
    fn test_parse_error() {
        let mut files = Files::new();
        let file = files.add(SourceFilePath::Builtin, "if ⊓!".into());
        let err = parse_raw(file.id, &file.source).unwrap_err().diagnostic();
        assert_eq!((err.span().start(), err.span().end()), (6, 7));
        let rendered = err.into_string(&files);
        assert!(rendered.contains("<builtin>:1:5"));
        assert!(rendered.contains(r#"Expected "{""#));

        let doc = VersionedTextDocumentIdentifier::new("file:///p.heyvl".parse().unwrap(), 1);
        let file = files.add_or_update_uri(doc, "{\n  assert \"😀\"".into());
        let eof = parse_raw(file.id, &file.source).unwrap_err().diagnostic();
        let end = Position::new(1, 13);
        assert_eq!(eof.span().to_lsp(&files).unwrap().1, Range::new(end, end));
        assert!(eof.into_string(&files).contains("assert \"😀\""));
    }

    #[test]
    fn test_parser_mode_switching() {
        let source = "n - i + x";
        let old_expr = parse_expr_with_mode(FileId::DUMMY, source, ParserMode::Old).unwrap();
        let new_expr = parse_expr_with_mode(FileId::DUMMY, source, ParserMode::New).unwrap();

        assert_eq!(pretty_string(&old_expr), "(n - (i + x))");
        assert_eq!(pretty_string(&new_expr), "((n - i) + x)");

        match parse_expr_with_mode(FileId::DUMMY, source, ParserMode::Both) {
            Err(ParseError::ChangedPrecedence(_)) => {}
            res => panic!("expected changed-precedence error, got {res:?}"),
        }
    }
}
