import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync } from 'node:fs';
import { toMdast } from 'hast-util-to-mdast';
import { toString } from 'hast-util-to-string';
import { gfmTableToMarkdown } from 'mdast-util-gfm-table';
import { toMarkdown } from 'mdast-util-to-markdown';
import { visit } from 'unist-util-visit';

const revision = execFileSync('git', ['rev-parse', 'HEAD'], { encoding: 'utf8' }).trim();
const edition = `Soro · experimental · default protocol 30 · [source](https://github.com/tomerweller/sorolang/tree/${revision})`;
const entries = new Map();

// Use the built article so MDX tables, example inclusions and signatures match the site.
export function exportPage(file, tree) {
  let title, article, canonical;
  visit(tree, 'element', node => {
    if (node.tagName === 'h1') title = toString(node);
    if (node.properties.className?.includes('sl-markdown-content')) article = node;
    if (node.properties.rel?.includes('canonical')) canonical = node.properties.href;
  });
  if (!title || !article || !canonical) throw Error(`Missing article metadata: ${file}`);
  visit(article, 'element', node => {
    node.children = node.children.filter(child =>
      child.tagName !== 'figcaption' && !child.properties?.className?.includes('sl-anchor-link'));
    if (node.tagName === 'a') node.properties.href = new URL(node.properties.href, canonical).href;
  });
  const md = toMdast(article, { handlers: {
    pre(_, node) {
      // Expressive Code wraps each line in a div, including blank lines.
      const lines = [];
      visit(node, 'element', line => {
        if (line.properties.className?.includes('ec-line')) lines.push(toString(line).trimEnd());
      });
      if (!lines.length) throw Error(`Missing code lines: ${file}`);
      return { type: 'code', lang: node.properties.dataLanguage, value: lines.join('\n') };
    },
  } });
  const body = toMarkdown(md, { extensions: [gfmTableToMarkdown({ tablePipeAlign: false })] });
  if (!body.trim() || /`(?:helper|builtin):|```soro\n```/.test(body)) throw Error(`Incomplete Markdown: ${file}`);
  writeFileSync(file.replace(/html$/, 'md'), `# ${title}\n\n${edition} · [Web](${canonical})\n\n${body}`);
  const url = new URL('index.md', canonical);
  if (url.pathname !== file.replace(/^dist/, '/sorolang').replace(/html$/, 'md')) {
    throw Error(`Markdown URL does not match output: ${url}`);
  }
  entries.set(file, `- [${title}](${url})`);
}

export function writeIndex() {
  const start = ['start', 'tallies', 'testing', 'test-reference', 'cli'].map(name => `dist/${name}/index.html`);
  const rest = [...entries.keys()].filter(file => !start.includes(file)).sort();
  const list = files => files.map(file => {
    if (!entries.has(file)) throw Error(`Missing guide: ${file}`);
    return entries.get(file);
  }).join('\n');
  const index = `# Soro\n\n> ${edition}. Write Soroban contracts in Soro. Pass the contract, not its companion, to \`soro test\`.\n\n## Build and test\n\n${list(start)}\n\n## Reference and guides\n\n${list(rest)}\n`;
  writeFileSync('dist/llms.txt', index);

  const tallies = readFileSync('dist/tallies/index.md', 'utf8');
  for (const file of ['tallies.soro', 'tallies.test.soro']) {
    const source = readFileSync(`../examples/tallies/${file}`, 'utf8').trimEnd();
    if (!tallies.includes(source)) throw Error(`Markdown lost ${file}`);
  }
  if (!readFileSync('dist/cli/index.md', 'utf8').includes('fmt [FILE.soro]')) {
    throw Error('Markdown lost the CLI table');
  }
}
