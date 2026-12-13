// The docs and the isolated Monaco frame share only this interface.
type Position = {line: number; character: number};
export type Span = {start: Position; end: Position};
type Label = {range: Span; message: string};
export type Result = {
  state?: string;
  ms?: number;
  procedures: {range: Span; result: string; name: string}[];
  diagnostics: (Label & {severity: number; related: Label[]})[];
};

export type EditorOptions = {source: string; args: string[]; dark: boolean; compact: boolean};
type Host = {
  changed(text: string): void;
  contentHeightChanged(height: number): void;
  verify(): void;
};
export type Editor = {
  version: string;
  present(active: boolean): void;
  verify(explain: boolean, focus: boolean): Promise<Result | undefined>;
  stop(): Promise<void>;
  setTheme(dark: boolean): Promise<void>;
  replace(text: string): void;
  reveal(range: Span): void;
};

declare global {
  interface Window {
    openHeyvl(options: EditorOptions, host: Host): Promise<Editor>;
  }
}
