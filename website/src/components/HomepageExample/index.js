import React, {useState} from 'react';
import Link from '@docusaurus/Link';
import CodeBlock from '@theme/CodeBlock';
import Heading from '@theme/Heading';
import geometricRuntime from '@site/static/examples/geometric-runtime.heyvl?raw';
import styles from './styles.module.css';

const explanations = [
  {
    id: 'program',
    title: 'Program',
    lines: '{6,8-11}',
    content: (
      <p>
        Each <code>reward 1</code> counts one coin flip, including the final heads.
        On heads, <code>flip(0.5)</code> returns true and the loop stops.
      </p>
    ),
  },
  {
    id: 'specification',
    title: 'Specification',
    lines: '{1-4}',
    content: (
      <p>
        A <code>coproc</code> checks an upper bound.
        Here, <code>pre 2</code> bounds the expected total cost by 2, and <code>post 0</code> adds no cost after the loop.
        The <code>@ert</code> annotation selects expected-runtime reasoning.
      </p>
    ),
  },
  {
    id: 'invariant',
    title: 'Invariant',
    lines: '{7}',
    content: (
      <>
        <p>
          The invariant <code>[!done] * 2</code> bounds the expected number of remaining coin flips by 2 while the loop runs and by 0 once it stops.
          One iteration preserves the bound.
        </p>
        <p className={styles.equation}>1 + ½ · 0 + ½ · 2 = 2</p>
      </>
    ),
  },
  {
    id: 'verification',
    title: 'Verification',
    lines: '{1-4,7}',
    content: (
      <p>
        Caesar checks that the invariant holds initially, that one iteration preserves it, and that it covers the cost on exit.
      </p>
    ),
  },
];

export default function HomepageExample() {
  const [selected, setSelected] = useState('program');
  const active = explanations.find(({id}) => id === selected);

  return (
    <section className={styles.example} aria-labelledby="example">
      <div className="container">
        <div className={styles.heading}>
          <Heading as="h2" id="example">Example: Expected Runtime of the Geometric Loop</Heading>
          <p>
            We flip a fair coin until it shows heads.
            There is no limit on how many tails we might see first.
            How many coin flips do we need on average?
          </p>
        </div>
        <div className={styles.controls} role="group" aria-label="Highlight example lines">
          {explanations.map(({id, title}, index) => (
            <button type="button" key={id} aria-pressed={selected === id} aria-controls="geometric-code" onClick={() => setSelected(id)}>
              <span aria-hidden="true">{index + 1}</span>
              {title}
            </button>
          ))}
        </div>
        <div className={styles.layout}>
          <div className={styles.codeColumn}>
            <div id="geometric-code" className={styles.code} role="region" aria-label="Geometric loop in HeyVL">
              <CodeBlock language="heyvl" title="geometric-runtime.heyvl" showLineNumbers metastring={active.lines}>
                {geometricRuntime}
              </CodeBlock>
            </div>
            <div className={styles.result}>
              <span className={styles.check} aria-hidden="true">✓</span>
              <div><strong>Verified example</strong><br />The expected number of coin flips is at most 2.</div>
            </div>
            <Link className="button button--primary" to="/docs/getting-started/first-example">Try the first example</Link>
          </div>
          <div>
            {explanations.map(({id, title, content}, index) => (
              <div className={`${styles.explanation} ${selected === id ? styles.selected : ''}`} key={id}>
                <h3>
                  <button className={styles.explanationButton} type="button" aria-pressed={selected === id} aria-controls="geometric-code" onClick={() => setSelected(id)}>
                    <span className={styles.number} aria-hidden="true">{index + 1}</span>{title}
                  </button>
                </h3>
                {content}
              </div>
            ))}
          </div>
        </div>
      </div>
    </section>
  );
}
