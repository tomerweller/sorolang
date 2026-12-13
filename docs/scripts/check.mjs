import { spawnSync } from 'node:child_process';
import { globSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { unified } from 'unified';
import parse from 'remark-parse';
import { visit } from 'unist-util-visit';
import { builtins, expand, modules } from './sources.mjs';

const cli = process.env.SORO ?? resolve('../target/debug/soro');
const parser = unified().use(parse);
const dir = mkdtempSync(join(tmpdir(), 'soro-docs-'));
const file = join(dir, 'main.soro');
const missing = new Set(modules.keys());
let checked = 0, tested = 0, rejected = 0;
let reference = '';

try {
  for (const path of globSync('src/content/docs/**/*.md{,x}')) {
    const text = readFileSync(path, 'utf8');
    if (path.includes('/library/')) reference += text;
    visit(parser.parse(text), 'code', node => {
      if (node.lang !== 'soro') return;
      const location = `${path}:${node.position.start.line}`;
      const code = expand(node);
      const meta = node.meta ?? '';
      if (meta.startsWith('api=')) {
        missing.delete(meta.slice(4));
        return;
      }
      if (meta === 'fragment' && !/\bcontract\s+\w+\s*\{/.test(code)) return;
      const failure = meta.match(/^compile_fail (.+)$/)?.[1];
      if (meta && !failure && !meta.startsWith('example=')) throw Error(`${location}: invalid metadata ${meta}`);
      writeFileSync(file, code);
      const test = !failure && /\btest\s*"/.test(code);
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
  for (const name of builtins) {
    if (!reference.includes('`' + name + '(') && !reference.includes('`' + name + '::')) {
      throw Error(`Missing built-in: ${name}`);
    }
  }
  if (!tested || !checked || !rejected) throw Error('Missing executable documentation cases');
  console.log(`${checked} compiled, ${tested} tested, ${rejected} expected errors, ${modules.size} module APIs, ${builtins.size} built-ins`);
} finally {
  rmSync(dir, { recursive: true, force: true });
}
