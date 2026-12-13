import React from 'react';
import type {Result, Span} from '../../../playground/api';
import {outcomes} from './outcomes';
import styles from './styles.module.css';

export function detailsLabel({diagnostics, procedures}: Result) {
  if (diagnostics.length) return diagnostics.length === 1 ? '1 diagnostic' : diagnostics.length + ' diagnostics';
  if (procedures.length > 1) return 'Procedures';
}

export function Results({result, reveal}: {result: Result; reveal: (range: Span) => void}) {
  return <>
    {result.procedures.length > 1 && result.procedures.map(({range, name, result: state}, i) =>
      <button key={i} className={styles.row} onClick={() => reveal(range)}>
        <span>L{range.start.line + 1}</span><code>{name}</code>
        <span className={styles.procedure} data-verified={state === 'verified'}>{outcomes[state]?.label ?? state}</span>
      </button>)}
    {result.diagnostics.map(({range, message, severity, related}, i) => {
      const [headline, ...details] = message.split('\n');
      return <div key={i} className={styles.diagnostic}>
        <button className={styles.row} onClick={() => reveal(range)}>
          <span className={severity === 0 ? styles.error : undefined}>L{range.start.line + 1}</span>
          <span className={styles.headline}>
            {headline}
            {details.length > 0 && <span className={styles.message}>{details.join('\n').trimEnd().replace(/^\n+/, '')}</span>}
          </span>
        </button>
        {related.length > 0 && <ul className={styles.related}>
          {related.map((label, index) => <li key={index}>
            <button className={styles.row} onClick={() => reveal(label.range)}>
              <span>L{label.range.start.line + 1}</span>
              <span className={styles.message}>{label.message}</span>
            </button>
          </li>)}
        </ul>}
      </div>;
    })}
  </>;
}
