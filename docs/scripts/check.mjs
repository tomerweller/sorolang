import { spawnSync } from 'node:child_process';
import { globSync, mkdtempSync, readFileSync, symlinkSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { unified } from 'unified';
import parse from 'remark-parse';
import { visit } from 'unist-util-visit';
import { builtins, expand, modules, testHelpers } from './sources.mjs';

const cli = process.env.SORO ?? resolve('../target/debug/soro');
const parser = unified().use(parse);
const dir = mkdtempSync(join(tmpdir(), 'soro-docs-'));
const file = join(dir, 'main.soro');
const companion = join(dir, 'main.test.soro');
const missing = new Set(modules.keys());
let checked = 0, tested = 0, rejected = 0;
let reference = '';
const testing = readFileSync('src/content/docs/testing.md', 'utf8');

try {
  symlinkSync(resolve('../packages'), join(dir, 'packages'), 'dir');
  for (const path of ['../README.md', ...globSync('src/content/docs/**/*.md{,x}')]) {
    const text = readFileSync(path, 'utf8');
    if (path.includes('/library/')) reference += text;
    let previousContract;
    visit(parser.parse(text), 'code', node => {
      if (node.lang !== 'soro') return;
      const location = `${path}:${node.position.start.line}`;
      const code = expand(node);
      const meta = node.meta ?? '';
      const paired = previousContract;
      previousContract = !meta && /\bcontract\s+\w+\s*\{/.test(code) ? code : undefined;
      if (meta.startsWith('api=')) {
        missing.delete(meta.slice(4));
        return;
      }
      if (meta === 'fragment' && !/\bcontract\s+\w+\s*\{/.test(code)) return;
      const failure = meta.match(/^compile_fail (.+)$/)?.[1];
      rmSync(companion, { force: true });
      if (meta === 'companion') {
        if (!paired) throw Error(`${location}: missing preceding contract`);
        writeFileSync(file, paired);
        writeFileSync(companion, code);
      } else {
        if (meta && !failure && !meta.startsWith('example=')) throw Error(`${location}: invalid metadata ${meta}`);
        writeFileSync(file, code);
      }
      const test = meta === 'companion' || (!failure && /\btest\s*"/.test(code));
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
  for (const name of testHelpers) {
    if (!testing.includes('`' + name + '(')) throw Error(`Missing test helper: ${name}`);
  }
  for (const name of builtins) {
    if (!reference.includes('`' + name + '(') && !reference.includes('`' + name + '::')) {
      throw Error(`Missing built-in: ${name}`);
    }
  }
  if (!tested || !checked || !rejected) throw Error('Missing executable documentation cases');
  console.log(`${checked} compiled, ${tested} tested, ${rejected} expected errors, ${modules.size} module APIs, ${builtins.size} built-ins, ${testHelpers.size} test helpers`);
} finally {
  rmSync(dir, { recursive: true, force: true });
}
