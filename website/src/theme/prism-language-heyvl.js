(function (Prism) {
  // Support four levels of nested comments, following Prism's Rust grammar.
  let blockComment = '(?!)';
  for (let depth = 0; depth < 4; depth++) {
    blockComment = String.raw`\/\*(?:[^*/]|\*(?!\/)|\/(?!\*)|${blockComment})*(?:\*\/|$)`;
  }

  Prism.languages.heyvl = {
    'comment': {
      pattern: RegExp(/\/\/[^\r\n]*|/.source + blockComment),
      greedy: true
    },
    'string': {
      pattern: /"[^"]*(?:"|$)/,
      greedy: true
    },
    'annotation': {
      pattern: /@[ \t]*(?:[_a-zA-ZΓΔΘΛΞΠΣΦΨΩα-ξπ-ω𝔄𝔅ℭ𝔇-𝔊ℌℑ𝔍-𝔔ℜ𝔖-𝔜ℨ𝔞-𝔷][0-9']*)+/u,
      alias: 'keyword'
    },
    'keyword': [
      {
        pattern: /(^|[^\\\p{L}_0-9'])(?:var|(?:co)?assume|(?:co)?assert|(?:co)?negate|(?:co)?validate|if|else|(?:co)?proc|pre|post|(?:co)?compare|tick|reward|weigh|while|(?:co)?havoc|domain|func|axiom|label)(?![\p{L}_0-9'])/u,
        lookbehind: true
      },
      /->/
    ],
    'boolean': {
      pattern: /(^|[^\\\p{L}_0-9'])(?:false|true)(?![\p{L}_0-9'])/u,
      lookbehind: true
    },
    'number': [
      {
        // Keep integer fractions together without consuming part of a decimal denominator.
        pattern: /(^|[^\\\p{L}_0-9'])(?:[0-9]+\/[0-9]+(?![0-9.])|[0-9]+(?:\.[0-9]+)?)/u,
        lookbehind: true
      },
      /∞|\\infty(?![\p{L}_0-9'])/u
    ],
    'builtin': [
      {
        pattern: /(^|[^\\\p{L}_0-9'])(?:Bool|Int|UInt|Uint|Real|UReal|EUReal|Realplus|ite|let|flip|pow)(?![\p{L}_0-9'])/u,
        lookbehind: true
      },
      /\[\]/
    ],
    'operator': [
      {
        pattern: /(^|[^\\\p{L}_0-9'])(?:forall|exists|inf|sup)(?![\p{L}_0-9'])/u,
        lookbehind: true
      },
      /\\(?:cap|cup|oplus)(?![\p{L}_0-9'])/u,
      /[!¬][ \t]*\?|==>|<==|!=|==|<=|>=|&&|\|\||[!?~+*%<>=≤≥≠∧∨¬∀∃→←↘↖⊓⊔⊕-]|\/(?![/*])|\[(?!\])|\]/
    ],
    'punctuation': /[{}(),:;.]/
  };
}(Prism));
