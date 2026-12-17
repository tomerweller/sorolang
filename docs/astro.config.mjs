import { defineConfig } from 'astro/config';
import { unified } from '@astrojs/markdown-remark';
import starlight from '@astrojs/starlight';
import soro from './src/soro.tmLanguage.json' with { type: 'json' };
import { builtins, includeSoro, testHelpers } from './scripts/sources.mjs';

// Insert before the general call rule. Function declarations retain their own scope.
soro.patterns.unshift({
  name: 'support.function.soro',
  match: `\\b(${[...new Set([...builtins, ...testHelpers])].join('|')})\\b(?=\\s*(?:\\(|::<))`,
});

export default defineConfig({
  site: 'https://tomerweller.com',
  base: '/sorolang',
  markdown: { processor: unified({ remarkPlugins: [includeSoro] }) },
  integrations: [starlight({
    title: 'soro',
    logo: { src: './src/soro.svg' },
    favicon: '/soro.svg',
    social: [{ icon: 'github', label: 'GitHub', href: 'https://github.com/tomerweller/sorolang' }],
    customCss: ['./src/tile.css'],
    expressiveCode: {
      shiki: { langs: [soro] },
      themes: ['github-dark', 'github-light'],
    },
    sidebar: [
      'index', 'start', 'tallies', 'testing', 'composition', 'cli', 'test-reference',
      { label: 'Language reference', items: [
        'language/syntax', 'language/types', 'language/expressions',
        'language/functions', 'language/data', 'language/collections',
        'language/storage', 'language/auth', 'language/events',
        'language/calls', 'language/modules',
      ] },
      { label: 'Standard library', items: [
        'library/builtins', 'library/collections', 'library/crypto',
        'library/tokens', 'library/access', 'library/accounts', 'library/extensions', 'library/amm', 'library/protocols',
      ] },
      { label: 'Formal verification', items: ['verification', 'verification/host', 'verification/status'] },
      'compare',
    ],
  })],
});
