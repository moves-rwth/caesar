import React, {useEffect, useRef, useState} from 'react';
import Layout from '@theme/Layout';
import BrowserOnly from '@docusaurus/BrowserOnly';
import Link from '@docusaurus/Link';
import {playgroundExamples, exampleUrl, programInfo, categories, papers, techniques, topics} from '../heyvl-examples/catalog.mjs';
import {EMPTY_FILTERS, exampleSource, filterExamples} from '../heyvl-examples/exampleFilters.mjs';
import {playgroundPath, sharedSource} from '../heyvl-examples/share.mjs';
import Playground from './Playground';
import {Icon} from './Playground/Icon';
import styles from './Playground/styles.module.css';

function choices(query: string) {
  const matches = filterExamples(playgroundExamples, {...EMPTY_FILTERS, q: query}, {categories, papers, techniques, topics});
  return matches.flatMap(example => example.variants.map(variant => ({
    ...programInfo(example.id, variant),
    title: example.title,
    label: variant.label,
    path: variant.sourcePath,
    url: exampleUrl(example),
  })));
}

type Choice = ReturnType<typeof choices>[number];

function Picker({selected, choose}: {selected: Choice; choose(value: Choice): void}) {
  const input = useRef<HTMLInputElement>(null);
  const [query, setQuery] = useState<string | null>(null);
  const [index, setIndex] = useState(0);
  const open = query !== null;
  const matches = open ? choices(query) : [];

  useEffect(() => {
    if (query !== null) document.getElementById('program-' + index)?.scrollIntoView({block: 'nearest'});
  }, [index, query]);

  function changeQuery(value: string) {
    setIndex(0);
    setQuery(value);
  }

  function accept(item: Choice) {
    choose(item);
    input.current?.blur();
  }

  return <div className={styles.picker}>
    <Icon name={open ? 'search' : 'layers'} />
    {!open && <Icon name="down" />}
    <input ref={input} role="combobox" aria-label="Search examples" aria-autocomplete="list"
      aria-expanded={open} aria-controls="programs" aria-activedescendant={open && matches[index] ? 'program-' + index : undefined}
      placeholder="Search examples…"
      title={open ? undefined : selected.title + ' · ' + selected.label}
      value={query ?? selected.title}
      onFocus={() => changeQuery('')}
      onBlur={() => setQuery(null)}
      onChange={event => changeQuery(event.target.value)}
      onKeyDown={event => {
        if (event.key === 'Escape') input.current?.blur();
        if (event.key === 'Enter' && matches[index]) accept(matches[index]);
        if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
          event.preventDefault();
          setIndex(Math.max(0, Math.min(matches.length - 1, index + (event.key === 'ArrowDown' ? 1 : -1))));
        }
      }} />
    {open && <div className={styles.options} role="listbox" id="programs" onMouseDown={event => event.preventDefault()}>
      {!matches.length && <div>No matching examples</div>}
      {matches.map((item, i) => <React.Fragment key={item.id}>
        {matches[i - 1]?.title !== item.title && <strong>{item.title}</strong>}
        <div id={'program-' + i} role="option" aria-label={item.title + ' · ' + item.label}
          aria-selected={index === i} onClick={() => accept(item)}>
          {item.label}{selected.id === item.id && <Icon name="check" />}
        </div>
      </React.Fragment>)}
    </div>}
  </div>;
}

function Workspace({sources}: {sources: Record<string, string>}) {
  const [selected, select] = useState(() => {
    const id = new URLSearchParams(location.search).get('example');
    const all = choices('');
    return all.find(p => p.id === id) ?? all[0];
  });
  const drafts = useRef(new Map<string, string>());
  const [link, setLink] = useState<'loading' | 'invalid' | 'ready'>('loading');

  useEffect(() => {
    sharedSource(location.hash).then(code => {
      if (code !== undefined) drafts.current.set(selected.id, code);
      setLink('ready');
    }).catch(() => setLink('invalid'));
  }, []);

  if (link === 'loading') return null;
  if (link === 'invalid') return <main className={styles.page}>
    <h1>Caesar Playground</h1>
    <p>The shared program could not be decoded.
      The link may be incomplete.</p>
    <a href="/playground">Open the playground with a fresh example</a>
  </main>;

  function choose(next: Choice) {
    select(next);
    window.history.replaceState(window.history.state, '', playgroundPath(next.id));
  }

  const source = exampleSource(sources[selected.path]);
  return <main className={styles.page}>
    <div className={styles.heading}>
      <h1>Caesar Playground</h1>
      <Picker selected={selected} choose={choose} />
      <Link className={styles.read} to={selected.url} target="_blank" rel="noopener noreferrer">
        <Icon name="book" /> Read example
      </Link>
    </div>
    <Playground key={selected.id} program={{...selected, source}} initial={drafts.current.get(selected.id) ?? source}
      onChange={text => drafts.current.set(selected.id, text)} />
  </main>;
}

export default function PlaygroundPage({sources}: {sources: Record<string, string>}) {
  return (
    <Layout title="Caesar Playground" description="Edit HeyVL programs and verify them with Caesar in your browser." noFooter>
      <BrowserOnly>{() => <Workspace sources={sources} />}</BrowserOnly>
    </Layout>
  );
}
