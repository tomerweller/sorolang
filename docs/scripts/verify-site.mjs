import { globSync, readFileSync, statSync } from 'node:fs';
import { fromHtml } from 'hast-util-from-html';
import { visit } from 'unist-util-visit';
import { exportPage, writeIndex } from './markdown.mjs';

// Verify the output actually served by Pages, including generated sidebar links.
const prefix = '/sorolang/';
const base = new URL(prefix, 'https://site.invalid');
const pages = new Map();
const links = [];
let highlighted = 0;
for (const file of globSync('dist/**/*.html')) {
  const tree = fromHtml(readFileSync(file, 'utf8'));
  const ids = new Set();
  pages.set(file, ids);
  visit(tree, 'element', node => {
    const { id, href, src, dataLanguage } = node.properties;
    if (id) ids.add(id);
    for (const link of [href, src]) {
      if (typeof link === 'string' && !/^(?:[a-z][\w+.-]*:|\/\/)/i.test(link)) links.push([file, link]);
    }
    if (node.tagName !== 'pre' || dataLanguage !== 'soro') return;
    // Shiki's plain-text fallback can still have a language label.
    const styles = new Set();
    visit(node, 'element', token => {
      if (token.properties.style) styles.add(token.properties.style);
    });
    if (styles.size < 2) throw Error(`${file}: Soro block missing syntax highlighting`);
    highlighted++;
  });
  if (file.endsWith('/index.html')) exportPage(file, tree);
}
writeIndex();
if (!highlighted) throw Error('No highlighted Soro examples found');

for (const [file, link] of links) {
  const url = new URL(link, new URL(file.slice('dist/'.length), base));
  const path = decodeURIComponent(url.pathname);
  if (!path.startsWith(prefix) || path.split('/').includes('..')) throw Error(`${file}: outside Pages base: ${link}`);
  let target = `dist/${path.slice(prefix.length)}`;
  let stat = statSync(target, { throwIfNoEntry: false });
  if (stat?.isDirectory()) {
    target = `${target.replace(/\/$/, '')}/index.html`;
    stat = statSync(target, { throwIfNoEntry: false });
  }
  const anchor = decodeURIComponent(url.hash.slice(1));
  if (!stat?.isFile() || (anchor && !pages.get(target)?.has(anchor))) {
    throw Error(`${file}: broken link ${link}`);
  }
}
console.log(`Verified ${highlighted} highlighted Soro blocks and ${links.length} internal links and assets`);
