const fs = require('node:fs');
const path = require('node:path');
const {pathToFileURL} = require('node:url');

module.exports = function heyvlExamples(context) {
  const catalogPath = path.join(context.siteDir, 'src/heyvl-examples/catalog.mjs');
  return {
    name: 'heyvl-examples',
    async loadContent() {
      const catalogUrl = pathToFileURL(catalogPath).href;
      const catalog = await import(`${catalogUrl}?mtime=${fs.statSync(catalogPath).mtimeMs}`);
      const {validateCatalog} = await import(pathToFileURL(path.join(__dirname, 'validate.mjs')).href);
      validateCatalog(catalog, context.siteDir);
      if (!context.siteConfig.customFields.playground) return;

      const variants = catalog.playgroundExamples.flatMap(example => example.variants);
      return Object.fromEntries(variants.map(({sourcePath}) => [
        sourcePath, fs.readFileSync(path.resolve(context.siteDir, '..', sourcePath), 'utf8'),
      ]));
    },
    async contentLoaded({content, actions}) {
      if (!content) return;
      actions.addRoute({
        path: '/playground',
        component: '@site/src/components/PlaygroundPage.tsx',
        modules: {sources: await actions.createData('sources.json', JSON.stringify(content))},
      });
    },
    getPathsToWatch() {
      return [
        catalogPath,
        path.join(context.siteDir, 'static/examples/*.heyvl'),
        path.join(context.siteDir, 'docs/getting-started/zoo/*.mdx'),
        path.join(context.siteDir, '../tests/**/*.heyvl'),
      ];
    },
    configureWebpack(_config, isServer) {
      return {
        module: {
          rules: [{
            test: /\.heyvl$/i,
            oneOf: [
              {resourceQuery: /^\?raw$/, type: 'asset/source'},
              {
                resourceQuery: /^\?download$/,
                type: 'asset/resource',
                generator: {
                  filename: 'assets/examples/[contenthash:8]/[name][ext]',
                  emit: !isServer,
                },
              },
            ],
          }],
        },
      };
    },
  };
};
