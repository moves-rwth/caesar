import test from 'node:test';
import assert from 'node:assert/strict';
import {playgroundLink, sharedSource} from './share.mjs';

const id = 'geometric-loop/invariant';

test('unmodified examples use only their catalog ID', async () => {
  const url = new URL(await playgroundLink(id), 'https://example.org');
  assert.equal(url.searchParams.get('example'), id);
  assert.equal(url.hash, '');
  assert.equal(await sharedSource(url.hash), undefined);
});

test('share links preserve empty, Unicode, and long edits', async () => {
  for (const code of ['', 'assert x ≤ ∞ // + % # & ?\n', 'proc check() -> () {}\n'.repeat(10000)]) {
    const url = new URL(await playgroundLink(id, code), 'https://example.org');
    assert.match(url.hash, /^#z=[\w-]+$/);
    assert.equal(await sharedSource(url.hash), code);
    await assert.rejects(sharedSource(url.hash.slice(0, -4)));
  }
});
