# Website

This website is built using [Docusaurus 3](https://docusaurus.io/).
Use Node.js 22.12 or newer (Node.js 24 is used in CI) and Yarn Classic 1.22.

### Installation

```
$ yarn install --frozen-lockfile
```

### Local Development

```
$ yarn start
```

This command starts a local development server and opens up a browser window.
Most changes are reflected live without having to restart the server.

### Caesar Playground

A documentation-only checkout needs only the website dependencies.
To include the playground, install the [WebAssembly build tools](../wasm/README.md), activate Emscripten and run these commands from `website`.

```sh
yarn --cwd ../vscode-ext install --frozen-lockfile
npm ci --prefix playground
yarn build:playground
yarn start
```

Docusaurus enables the playground route and the **Edit & Verify** buttons when it finds `static/heyvl-editor/index.html` at startup.
The playground uses the [Example Zoo catalog](src/heyvl-examples/catalog.mjs) for both the HeyVL files and the verification arguments.
A same-origin frame isolates Monaco and its VS Code services from the surrounding page.
The [frame interface](playground/api.ts) is shared by the inline editor and the full page.

Docusaurus reloads changes to the page and controls during development.
After changing the frame or the extension, run `npm run build --prefix playground` and restart the site.
After changing Caesar, run `yarn build:playground` instead to rebuild the worker too.

To check the static site as served by GitHub Pages, run the following commands after building the playground.
The browser test opens an example from the docs and checks both verification and refutation.

```sh
yarn build
cd playground
npx playwright install --only-shell chromium
npm test
```

### Build

```
$ yarn build
```

This command generates static content into the `build` directory and can be served using any static contents hosting service.

### Social Previews

The website uses `static/img/social-card-v2.png` (1200 × 630) as its default sharing image.
The matching GitHub export is `static/img/social-card-github.png` (1280 × 640).
Both have editable, self-contained SVG sources alongside them, using Helvetica, Menlo, and STIX Two Math with fallback fonts.
Keep the code excerpt aligned with the homepage example in `static/examples/geometric-runtime.heyvl` and the colors aligned with the homepage styles.

To regenerate the PNGs with [librsvg](https://gnome.pages.gitlab.gnome.org/librsvg/), run these commands from `website` with those fonts installed:

```sh
rsvg-convert -o static/img/social-card-v2.png static/img/social-card-v2.svg
rsvg-convert -o static/img/social-card-github.png static/img/social-card-github.svg
```

Check the exports at full size and thumbnail size after editing.
Keep the GitHub PNG below 1 MB and upload it separately under the repository's **Settings → General → Social preview**.
Deploying the website does not update the repository's preview image.
The default image dimensions and alternative text live in `docusaurus.config.js`; update them together with the image, and override them if a page introduces different artwork.

### Deployment

The [Pages workflow](../.github/workflows/website.yml) builds the playground before Docusaurus and tests the resulting site in Chromium.
Pull requests run the same checks.
Pushes to `main` and stable releases deploy the tested site from `main` to GitHub Pages.
