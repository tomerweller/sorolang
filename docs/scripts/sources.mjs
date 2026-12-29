import { globSync, readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { visit } from 'unist-util-visit';
import { execFileSync } from 'node:child_process';

// npm runs both scripts and Astro's bundled renderer from docs/.
const root = resolve('..');
export function source(path) {
  return readFileSync(resolve(root, path), 'utf8');
}

function buildCli() {
  const output = execFileSync('cargo', [
    'build', '--locked', '--bin', 'soro', '--quiet', '--message-format=json-render-diagnostics',
  ], { cwd: root, encoding: 'utf8' });
  const binaries = output.trim().split('\n').map(line => JSON.parse(line)).filter(m => m.executable);
  if (binaries.length !== 1) throw Error('Expected one soro executable from Cargo');
  return binaries[0].executable;
}

export const cli = process.env.SORO ?? buildCli();
export function help(...topic) {
  return execFileSync(cli, ['--help', ...topic], { encoding: 'utf8' }).trim().split('\n');
}
export const commands = help().map(line => line.split('\t'));
export const signatures = new Map();
function inventory(topic, prefix) {
  const names = new Set();
  for (const signature of help(topic)) {
    const name = signature.split('(')[0];
    names.add(name);
    if (signature === name) continue; // Generic operation: documented by overload.
    const key = `${prefix}:${name}`;
    signatures.set(key, [signatures.get(key), signature].filter(Boolean).join(', '));
  }
  return names;
}
export const builtins = inventory('builtins', 'builtin');
export const testHelpers = inventory('testing', 'helper');

export function expandSignatures(tree) {
  visit(tree, 'inlineCode', node => {
    if (!/^(builtin|helper):/.test(node.value)) return;
    const text = signatures.get(node.value);
    if (!text) throw Error(`Unknown signature: ${node.value}`);
    node.value = text;
  });
}

export const modules = new Map();
for (const file of globSync(['packages/**/*.soro', 'stdlib/stellar/*.soro'], { cwd: root })) {
  modules.set(file.replace(/^[^/]+\//, '').replace(/\.soro$/, ''), file);
}

export function expand(node) {
  const meta = node.meta ?? '';
  if (meta === 'template') return source('src/template.soro').trimEnd();
  if (meta.startsWith('example=')) {
    const path = meta.slice(8);
    if (!/^(?:[\w-]+\/)*\w+(?:\.test)?\.soro$/.test(path)) throw Error(`Bad example: ${path}`);
    return source(`examples/${path}`).trimEnd();
  }
  if (meta.startsWith('api=')) {
    const path = modules.get(meta.slice(4));
    if (!path) throw Error(`Unknown module: ${meta}`);
    const text = source(path);
    const contract = /^contract /m.test(text);
    const declarations = [];
    // Match whole interfaces before looking for functions inside a fragment.
    const members = /^(?:    )?(?:(?:use|export|module|const) .+|(?:struct|record) \w+\([^)]*\)|(?:policy|group|interface|record|(?:local )?struct|(?:pub )?(?:union|enum)|event|errors) [^{]*\{[^}]*\}|(?:(?:pub )?(?:view )?fn |(?:init|authorize)\()[^{]+)/gm;
    for (const [member] of text.matchAll(members)) {
      const line = member.trimEnd();
      if (contract && /^\s*(?:view )?fn /.test(line)) continue;
      declarations.push(line.startsWith('    ') ? line.replace(/^    /gm, '') : line);
    }
    if (!declarations.length) throw Error(`Empty module: ${path}`);
    const name = meta.slice(4);
    const usage = contract ? `module lib = "${name}"()` : `use "${name}"`;
    return [`// ${usage}`, ...declarations].join('\n');
  }
  return node.value;
}

export function includeSoro() {
  return tree => {
    expandSignatures(tree);
    visit(tree, 'link', node => {
      if (node.url.startsWith('/')) node.url = '/sorolang' + node.url;
    });
    visit(tree, 'code', node => {
      if (node.lang !== 'soro') return;
      node.value = expand(node);
      node.meta = null;
    });
  };
}
