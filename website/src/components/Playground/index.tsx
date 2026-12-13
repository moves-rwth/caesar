import type {Editor, Result} from '../../../playground/api';
import React, {useEffect, useRef, useState} from 'react';
import Link from '@docusaurus/Link';
import {useColorMode} from '@docusaurus/theme-common';
import * as Tooltip from '@radix-ui/react-tooltip';
import {playgroundLink, playgroundPath} from '../../heyvl-examples/share.mjs';
import {Icon} from './Icon';
import {Results, detailsLabel} from './Results';
import {outcome} from './outcomes';
import styles from './styles.module.css';

type Program = {id: string; source: string; args: string[]; filename: string};

function Tip({text, children}: {text: string; children: React.ReactElement}) {
  return <Tooltip.Root>
    <Tooltip.Trigger asChild>{children}</Tooltip.Trigger>
    <Tooltip.Content className={styles.tip} side="bottom" sideOffset={6} collisionPadding={8}>
      {text}
    </Tooltip.Content>
  </Tooltip.Root>;
}

const labels = {
  loading: 'Loading editor…',
  ready: 'Ready to verify',
  edited: 'Edited',
  running: 'Verifying…',
  stopped: 'Verification stopped',
  complete: '',
};
type Status = {phase: keyof typeof labels} | {phase: 'error'; message: string};

type Props = {
  program: Program;
  initial: string;
  compact?: boolean;
  autoFocus?: boolean;
  onChange(text: string): void;
};

export default function Playground({program, initial, compact = false, autoFocus = true, onChange}: Props) {
  const {colorMode} = useColorMode();
  const panel = useRef<HTMLDivElement>(null);
  const [fullscreen, setFullscreen] = useState(false);
  const api = useRef<Editor | null>(null);
  const busy = useRef(false);
  const explain = useRef<HTMLInputElement>(null);
  const [explainEnabled, setExplainEnabled] = useState(false);
  const [source, setSource] = useState(initial);
  const [status, setStatus] = useState<Status>({phase: 'loading'});
  const [result, setResult] = useState<Result>();
  const [showDetails, setShowDetails] = useState(false);
  const [copied, setCopied] = useState(false);
  const [shareNotice, setShareNotice] = useState<number | 'error'>();
  const dark = colorMode === 'dark';
  const dirty = source !== program.source;

  useEffect(() => { void api.current?.setTheme(dark); }, [dark]);

  useEffect(() => {
    function resize() {
      const active = document.fullscreenElement === panel.current;
      setFullscreen(active);
      api.current?.present(active);
    }
    document.addEventListener('fullscreenchange', resize);
    return () => document.removeEventListener('fullscreenchange', resize);
  }, []);

  function finish(next: Status, value?: Result) {
    busy.current = false;
    setResult(value);
    if (!value || !detailsLabel(value)) setShowDetails(false);
    setStatus(next);
  }

  function cancel(phase: 'edited' | 'stopped') {
    if (busy.current) void api.current?.stop();
    finish({phase});
  }

  async function verify(focus = true) {
    if (!api.current || busy.current) return;
    busy.current = true;
    // Keep the previous result in place during a recheck so the footer stays steady.
    setStatus({phase: 'running'});
    try {
      const value = await api.current.verify(!!explain.current?.checked, focus);
      if (value) finish({phase: 'complete'}, value);
    } catch (error) {
      finish({phase: 'error', message: 'Verification failed. ' + String(error)});
    }
  }

  async function open(frame: HTMLIFrameElement) {
    try {
      const editor = frame.contentWindow;
      if (!editor?.openHeyvl) throw new Error('Reload the page to try again.');
      api.current = await editor.openHeyvl({source: initial, args: program.args, dark, compact}, {
        changed(text) {
          cancel('edited');
          setSource(text);
          onChange(text);
          setCopied(false);
          setShareNotice(undefined);
        },
        contentHeightChanged(height) {
          panel.current?.style.setProperty('--editor-content-height', height + 'px');
        },
        verify: () => verify(),
      });
      if (!frame.isConnected) return;
      if (document.fullscreenElement === panel.current) api.current.present(true);
      if (initial === program.source) void verify(autoFocus);
      else finish({phase: 'ready'});
    } catch (error) {
      finish({phase: 'error', message: 'Could not load the editor. ' + String(error)});
    }
  }

  async function copyLink(link: Promise<string>) {
    try {
      if (window.ClipboardItem && navigator.clipboard?.write) {
        await navigator.clipboard.write([new ClipboardItem({'text/plain': link})]);
      } else {
        await navigator.clipboard.writeText(await link);
      }
      setCopied(true);
      window.setTimeout(() => setCopied(false), 2000);
    } catch {
      window.prompt('Copy the link to your program', await link);
    }
    setShareNotice((await link).length);
  }

  async function share() {
    // Browsers can block a new tab or clipboard write if we await compression first.
    const tab = compact ? window.open() : null;
    if (tab) tab.opener = null;
    const link = playgroundLink(program.id, dirty ? source : undefined)
      .then(path => new URL(path, window.location.origin).href);
    try {
      if (!compact) await copyLink(link);
      else if (tab) tab.location.replace(await link);
      else window.prompt('Open this link in a new tab', await link);
    } catch {
      tab?.close();
      setShareNotice('error');
    }
  }

  const running = status.phase === 'running';
  const message = status.phase === 'error' ? status.message : labels[status.phase];
  const fullscreenLabel = fullscreen ? 'Exit fullscreen' : 'Fullscreen';
  const shareLabel = compact ? 'Open in playground' : copied ? 'Copied!' : 'Copy link';
  const summary = result && outcome(result);
  const details = result && detailsLabel(result);
  return (
    <div ref={panel} className={compact && !fullscreen ? styles.inline : styles.full}>
      <div className={styles.toolbar}>
        <span className={styles.file} title={program.filename}>
          <Icon name="file" />
          <span>{program.filename}</span>
          {dirty && <span aria-label="Modified">•</span>}
        </span>
        {dirty && <Tip text="Reset to original">
          <button className={styles.tool} aria-label="Reset" onClick={() => api.current?.replace(program.source)}>
            <Icon name="reset" />
          </button>
        </Tip>}
        <Tip text="Download .heyvl">
          <a className={styles.tool} aria-label="Download" download={program.filename}
            href={'data:text/plain;charset=utf-8,' + encodeURIComponent(source)}><Icon name="download" /></a>
        </Tip>
        <Tip text={shareLabel}>
          {compact && !dirty ? <a className={styles.tool} aria-label={shareLabel} href={playgroundPath(program.id)} target="_blank" rel="noopener noreferrer">
            <Icon name="open" />
          </a> : <button className={styles.tool} aria-label={shareLabel} onClick={share}>
            <Icon name={compact ? 'open' : copied ? 'check' : 'link'} />
          </button>}
        </Tip>
        {typeof document !== 'undefined' && document.fullscreenEnabled && <Tip text={fullscreenLabel}>
          <button className={styles.tool} aria-label={fullscreenLabel}
            onClick={() => fullscreen ? document.exitFullscreen() : panel.current?.requestFullscreen()}>
            <Icon name={fullscreen ? 'shrink' : 'expand'} />
          </button>
        </Tip>}
        <Tip text="After verification, hover over a statement to see all VC steps. Leave blank lines above it to show steps inline.">
          <label className={styles.explain}>
            <input type="checkbox" ref={explain} disabled={running}
              onChange={event => setExplainEnabled(event.target.checked)} /> Explain VC
          </label>
        </Tip>
        <Tip text={running ? 'Stop verification' : 'Verify (Ctrl or ⌘ + Enter)'}>
          <button className={'button button--primary ' + styles.verify} type="button" disabled={!api.current}
            onClick={running ? () => cancel('stopped') : () => verify()}>
            <span aria-hidden={running}><Icon name="play" /> Verify</span>
            <span aria-hidden={!running}><Icon name="stop" /> Stop</span>
          </button>
        </Tip>
      </div>
      {shareNotice === 'error' && <div role="alert" className={styles.notice}>Cannot create a link in this browser.
        Download the HeyVL file to share it.</div>}
      {typeof shareNotice === 'number' && shareNotice > 2000 && <div role="status" className={styles.notice}>
        This link has {shareNotice.toLocaleString()} characters.
        Some apps may cut it short.
        You can also download the HeyVL file.
      </div>}
      <div className={styles.workspace}>
        <div className={styles.editorPane}>
          <iframe className={styles.editor} title={'HeyVL editor for ' + program.filename} src="/heyvl-editor/index.html"
            onLoad={event => void open(event.currentTarget)} />
        </div>
        {showDetails && result && <section className={styles.results} aria-label="Verification results">
          <Results result={result} reveal={range => api.current?.reveal(range)} />
        </section>}
      </div>
      <div className={styles.footer}>
        <div role="status" className={styles.summary}>
          {summary && <span aria-hidden={running} data-verified={summary.verified}>
            <summary.icon aria-hidden="true" width="21" height="21" />
            {summary.label}
            {result?.ms !== undefined && <span className={styles.elapsed}>{result.ms} ms</span>}
          </span>}
          {message && <span key={status.phase}>
            {running || status.phase === 'loading' ? <span className={styles.spinner} aria-hidden="true" />
              : <Icon name={status.phase === 'edited' ? 'edit' : 'file'} />}
            {message}
          </span>}
        </div>
        {details && <button className={styles.disclosure} aria-expanded={showDetails}
          onClick={() => setShowDetails(!showDetails)}>
          {details} <Icon name="down" />
        </button>}
        {program.args.length > 0 && <code>{program.args.join(' ')}</code>}
        {explainEnabled ? <span>Hover over a statement to see all VC steps.</span> :
          <span title={'Caesar ' + (api.current?.version ?? '')}>Runs in your browser · <Link
            to="/docs/getting-started/installation" target="_blank" rel="noopener noreferrer"
            title="Verification can be much faster with a local installation">Install locally for faster checks ↗</Link></span>}
      </div>
    </div>
  );
}
