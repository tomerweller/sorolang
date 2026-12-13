import { globSync, readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { visit } from 'unist-util-visit';

export function source(path) {
  return readFileSync(new URL(`../../${path}`, import.meta.url), 'utf8');
}

const root = fileURLToPath(new URL('../../', import.meta.url));
function rustModule(name) {
  return [`src/${name}.rs`, ...globSync(`src/${name}/**/*.rs`, { cwd: root })].map(source).join('\n');
}
export const builtins = new Set([...rustModule('ir').matchAll(/"@(\w+)\$?"/g)].map(match => match[1]));
// The test-only meter also mentions contract methods that are not helpers.
const runner = source('src/test_runner.rs') + source('src/test_runner/eval.rs');
export const testHelpers = new Set([...runner.matchAll(/"@(\w+)"/g)].map(match => match[1]));

export const modules = new Map();
for (const file of globSync(['packages/**/*.soro', 'stdlib/stellar/*.soro'], { cwd: root })) {
  modules.set(file.replace(/^[^/]+\//, '').replace(/\.soro$/, ''), file);
}

export function expand(node) {
  const meta = node.meta ?? '';
  if (meta.startsWith('example=')) {
    const path = meta.slice(8);
    if (!/^[\w/]+\.soro$/.test(path)) throw Error(`Bad example: ${path}`);
    return source(`examples/${path}`).trimEnd();
  }
  if (meta.startsWith('api=')) {
    const path = modules.get(meta.slice(4));
    if (!path) throw Error(`Unknown module: ${meta}`);
    const text = source(path);
    const declarations = text.match(/^    (?:export .+|pub (?:view )?fn [^{]+|init\([^{]+|error .+|(?:interface|struct|union|enum) \w+(?:: u32)? \{[^}]*\})/gm);
    if (!declarations) throw Error(`Empty module: ${path}`);
    const name = meta.slice(4);
    const usage = /^contract /m.test(text) ? `module lib = "${name}"()` : `use "${name}"`;
    return [`// ${usage}`, ...declarations.map(line => line.trim().replace(/\n    /g, '\n'))].join('\n');
  }
  return node.value;
}

export function includeSoro() {
  return tree => {
    visit(tree, 'link', node => {
      if (node.url.startsWith('/')) node.url = '/sorolang' + node.url;
    });
    visit(tree, 'code', node => {
      if (node.lang === 'lean4' && node.meta?.startsWith('example=')) {
        const file = node.meta.slice(8);
        if (!/^(?:\w+\/)*\w+\.spec\.lean$/.test(file)) throw Error(`Bad Lean example: ${file}`);
        node.value = source(`examples/${file}`).trimEnd();
        node.meta = null;
        return;
      }
      if (node.lang !== 'soro') return;
      node.value = expand(node);
      node.meta = null;
    });
  };
}
