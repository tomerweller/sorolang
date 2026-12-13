import { readFileSync } from 'node:fs';
import { visit } from 'unist-util-visit';

export function source(path) {
  return readFileSync(new URL(`../../${path}`, import.meta.url), 'utf8');
}

export const builtins = new Set([...source('src/ir.rs').matchAll(/"@(\w+)\$?"/g)].map(match => match[1]));
export const testHelpers = new Set([...source('src/test_runner.rs').matchAll(/"@(\w+)"/g)].map(match => match[1]));

// The expander is authoritative even when a module's contract name differs.
export const modules = new Map([...source('src/modules.rs').matchAll(
  /"(\w+)" => include_str!\("\.\.\/([^"]+\.soro)"\)/g
)].map(([, name, path]) => [name, path]));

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
    const declarations = text.match(/^    (?:pub (?:view )?fn [^{]+|init\([^{]+|error .+|(?:struct|union|enum) \w+(?:: u32)? \{[^}]*\})/gm);
    if (!declarations) throw Error(`Empty module: ${path}`);
    return declarations.map(line => line.trim().replace(/\n    /g, '\n')).join('\n');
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
