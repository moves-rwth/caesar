import {expect, test} from '@playwright/test';

test('embedded examples fit the program, including wrapped lines', async ({page}) => {
  await page.goto('/docs/getting-started/zoo/geometric-loop');
  const example = page.getByRole('region', {name: 'Upper bound by Park induction'});
  await example.getByRole('button', {name: 'Edit & Verify'}).click();
  await expect(example.getByRole('status')).toContainText('Verified');

  const editor = example.frameLocator('iframe');
  const lastLine = editor.locator('.view-line').last();
  for (const viewport of [{width: 1320, height: 960}, {width: 375, height: 667}]) {
    await page.setViewportSize(viewport);
    // The final brace should fit with less than one empty line below it.
    await expect.poll(() => lastLine.evaluate(line => {
      const {bottom, height} = line.getBoundingClientRect();
      const gap = window.innerHeight - bottom;
      return line.textContent === '}' && gap >= 0 && gap < height;
    })).toBe(true);
  }
});

test('the published site loads the editor on demand and verifies with Caesar', async ({page}) => {
  const assets: string[] = [];
  const errors: string[] = [];
  page.on('pageerror', error => errors.push(error.message));
  page.on('request', request => {
    const {pathname} = new URL(request.url());
    if (pathname.startsWith('/heyvl-editor/')) assets.push(pathname);
  });

  await page.goto('/docs/getting-started/zoo/geometric-loop');
  await expect(page.getByRole('link', {name: 'Playground', exact: true})).toHaveAttribute('href', '/playground');
  const edit = page.getByRole('button', {name: 'Edit & Verify'}).first();
  await expect(edit).toBeVisible();
  expect(assets).toEqual([]);

  await edit.click();
  const status = page.getByRole('status');
  await expect(status.getByText(/^Verified/)).toBeVisible();
  expect(assets.some(path => /\/caesar-.*\.wasm$/.test(path))).toBe(true);

  const open = page.getByRole('link', {name: 'Open in playground'});
  await expect(open).toHaveAttribute('href', /\/playground\?example=/);
  await page.goto((await open.getAttribute('href'))!);
  await expect(page.getByRole('heading', {name: 'Caesar Playground'})).toBeVisible();
  await expect(status.getByText(/^Verified/)).toBeVisible();

  const editor = page.frameLocator('iframe[title^="HeyVL editor"]');
  await editor.getByRole('textbox').first().focus();
  await page.keyboard.press('ControlOrMeta+a');
  await page.keyboard.insertText('proc check() -> () pre 2 post 1 { }');
  await expect(status.getByText('Edited')).toBeVisible();
  await page.getByRole('button', {name: 'Verify', exact: true}).click();
  await expect(status.getByText(/^Refuted/)).toBeVisible();
  await page.getByRole('button', {name: /diagnostic/}).click();
  await expect(page.getByRole('region', {name: 'Verification results'})).toContainText('Counter-example');
  expect(errors).toEqual([]);
});
