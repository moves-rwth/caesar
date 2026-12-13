import {defineConfig} from '@playwright/test';

const baseURL = 'http://127.0.0.1:4173';

export default defineConfig({
  testDir: './tests',
  timeout: 60_000,
  use: {baseURL},
  expect: {timeout: 15_000},
  webServer: {
    command: 'yarn --cwd .. serve --host 127.0.0.1 --port 4173 --no-open',
    url: baseURL,
  },
});
