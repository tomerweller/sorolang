import { spawnSync } from 'node:child_process';
import { globSync, mkdtempSync, readFileSync, symlinkSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { unified } from 'unified';
import parse from 'remark-parse';
import { visit } from 'unist-util-visit';
import { builtins, cli, expand, expandSignatures, modules, signatures, source, testHelpers } from './sources.mjs';

const parser = unified().use(parse);
const dir = mkdtempSync(join(tmpdir(), 'soro-docs-'));
const file = join(dir, 'main.soro');
const companion = join(dir, 'main.test.soro');
const missing = new Set(modules.keys());
let checked = 0, tested = 0, rejected = 0;
const missingSignatures = new Set(signatures.keys());
const reference = new Set();

try {
  symlinkSync(resolve('../packages'), join(dir, 'packages'), 'dir');
  for (const path of ['../README.md', '../conformance/README.md', ...globSync('src/content/docs/**/*.md{,x}')]) {
    const text = readFileSync(path, 'utf8');
    const tree = parser.parse(text);
    if (path === '../README.md' && !text.includes('```soro\n' + source('src/template.soro').trimEnd() + '\n```')) {
      throw Error('README quickstart must match src/template.soro');
    }
    visit(tree, 'inlineCode', ({value}) => {
      if (path.includes('/library/')) {
        if (value.startsWith('builtin:')) missingSignatures.delete(value);
        if (value.includes('(')) reference.add(value.split(/::<|\(/)[0]);
      }
      if (path.endsWith('/testing.md') && value.startsWith('helper:')) missingSignatures.delete(value);
    });
    expandSignatures(tree);
    let previousContract;
    visit(tree, 'code', node => {
      if (node.lang !== 'soro') return;
      const location = `${path}:${node.position.start.line}`;
      const code = expand(node);
      const meta = node.meta ?? '';
      const paired = meta.startsWith('companion=')
        ? expand({meta: meta.replace('companion=', 'example=')})
        : previousContract;
      previousContract = /\bcontract\s+\w+\s*\{/.test(code) ? code : undefined;
      if (meta.startsWith('api=')) {
        missing.delete(meta.slice(4));
        return;
      }
      if (meta === 'fragment' && !/\bcontract\s+\w+\s*\{/.test(code)) return;
      const failure = meta.match(/^compile_fail (.+)$/)?.[1];
      rmSync(companion, { force: true });
      const isCompanion = meta === 'companion' || meta.startsWith('companion=') || (meta.startsWith('example=') && meta.endsWith('.test.soro'));
      if (isCompanion) {
        if (!paired) throw Error(`${location}: missing preceding contract`);
        writeFileSync(file, paired);
        writeFileSync(companion, code);
      } else {
        if (meta && meta !== 'template' && !failure && !meta.startsWith('example=')) throw Error(`${location}: invalid metadata ${meta}`);
        writeFileSync(file, code);
      }
      const test = isCompanion || (!failure && /\btest\s*"/.test(code));
      const run = spawnSync(cli, [test ? 'test' : 'check', file], { encoding: 'utf8' });
      if (run.error) throw run.error;
      if (failure ? run.status !== 1 || !run.stderr.includes(failure) : run.status !== 0) {
        throw Error(`${location}: ${failure ? `expected rejection: ${failure}` : 'example failed'}\n${run.stderr}`);
      }
      if (failure) rejected++;
      else if (test) tested++;
      else checked++;
    });
  }
  if (!modules.size || missing.size) throw Error(`Missing module APIs: ${[...missing]}`);
  if (missingSignatures.size) throw Error(`Missing generated signatures: ${[...missingSignatures]}`);
  for (const name of builtins) {
    if (!signatures.has(`builtin:${name}`) && !reference.has(name)) {
      throw Error(`Missing built-in: ${name}`);
    }
  }
  if (!tested || !checked || !rejected) throw Error('Missing executable documentation cases');
  console.log(`${checked} compiled, ${tested} tested, ${rejected} expected errors, ${modules.size} module APIs, ${builtins.size} built-ins, ${testHelpers.size} test helpers`);
} finally {
  rmSync(dir, { recursive: true, force: true });
}
