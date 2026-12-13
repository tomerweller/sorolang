import { existsSync, globSync, readFileSync } from 'node:fs';
import { fromHtml } from 'hast-util-from-html';
import { visit } from 'unist-util-visit';

// Verify the output actually served by Pages, including generated sidebar links.
const prefix = '/sorolang/';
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
      if (link?.startsWith('/') || link?.startsWith('#')) links.push([file, link]);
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
}
if (!highlighted) throw Error('No highlighted Soro examples found');

for (const [file, link] of links) {
  const [path, anchor] = link.split('#');
  if (path && !path.startsWith(prefix)) throw Error(`${file}: outside Pages base: ${link}`);
  const target = path ? `dist/${path.slice(prefix.length)}${path.endsWith('/') ? 'index.html' : ''}` : file;
  if (!existsSync(target) || (anchor && !pages.get(target)?.has(decodeURIComponent(anchor)))) {
    throw Error(`${file}: broken link ${link}`);
  }
}
console.log(`Verified ${highlighted} highlighted Soro blocks and ${links.length} internal links and assets`);
