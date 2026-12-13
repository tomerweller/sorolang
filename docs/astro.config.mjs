import { defineConfig } from 'astro/config';
import { unified } from '@astrojs/markdown-remark';
import starlight from '@astrojs/starlight';
import soro from './src/soro.tmLanguage.json' with { type: 'json' };
import { builtins, includeSoro } from './scripts/sources.mjs';

// Insert before the general call rule. Function declarations retain their own scope.
soro.patterns.unshift({
  name: 'support.function.soro',
  match: `\\b(${[...builtins].join('|')})\\b(?=\\s*(?:\\(|::<))`,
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
    customCss: ['./src/ledger.css'],
    expressiveCode: {
      shiki: { langs: [soro] },
      themes: ['github-dark', 'github-light'],
      customizeTheme(theme) {
        const dark = theme.type === 'dark';
        theme.colors['editor.background'] = dark ? '#142724' : '#f0f4ef';
        for (const [scope, light, night] of [
          ['keyword.control', '#006d60', '#42c5a1'],
          ['storage.type', '#864327', '#ffc18a'],
          ['support.function', '#115891', '#8ad4ff'],
          ['entity.name.function', '#6841a2', '#d4b5ff'],
          ['string.quoted.single', '#935204', '#efbf65'],
          ['string.quoted.double', '#38621f', '#b9dd88'],
          ['keyword.operator', '#475854', '#bbd4cd'],
        ]) {
          theme.settings.push({ scope: `${scope}.soro`, settings: { foreground: dark ? night : light } });
        }
      },
    },
    sidebar: [
      'index', 'start',
      { label: 'Language reference', items: [
        'language/syntax', 'language/types', 'language/expressions',
        'language/functions', 'language/data', 'language/collections',
        'language/storage', 'language/auth', 'language/events',
        'language/calls', 'language/modules',
      ] },
      { label: 'Standard library', items: [
        'library/builtins', 'library/collections', 'library/crypto',
        'library/tokens', 'library/access', 'library/accounts',
      ] },
      'cli',
    ],
  })],
});
