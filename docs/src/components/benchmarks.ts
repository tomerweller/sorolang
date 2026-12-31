import data from '../../../conformance/benchmarks.json';
import status from '../../../conformance/status.json';
import { ms } from '../../../conformance/build_times.json';

export const labels = {
  modules: 'Deployable WASM bytes', core: 'Core WASM bytes',
  rebuild: 'Warm rebuild (ms)', lines: 'Source lines', cpu: 'CPU instructions',
  memory: 'Memory bytes', reads: 'Ledger reads', writes: 'Ledger writes',
};
export const names = {
  account: 'Custom account', atomic_multiswap: 'Atomic multiswap', atomic_swap: 'Atomic swap',
  auth: 'Authorization', contract: 'Deployed child', contract_a: 'Callee', contract_b: 'Caller',
  custom_types: 'Custom types', deployer: 'Deployer', errors: 'Errors', events: 'Events',
  hello_world: 'Hello world', increment: 'Counter', liquidity_pool: 'Liquidity pool',
  new_contract: 'Upgrade · new', old_contract: 'Upgrade · original', timelock: 'Timelock',
  token: 'Token', ttl: 'Storage TTL',
};
export const number = (n: number) => n.toLocaleString('en-US');
export const change = ([soro, rust]: number[]) => rust ? (soro / rust - 1) * 100 : soro ? Infinity : 0;
export const percent = (n: number) => !Number.isFinite(n) ? '—'
  : n === 0 ? '0%' : `${n > 0 ? '+' : '−'}${Math.abs(n).toFixed(1)}%`;

type Metric = keyof typeof labels;
type Case = keyof typeof names;
const last = {
  auth: 'increment', contract_b: 'add_with', custom_types: 'get_state', errors: 'increment (rejected)',
  events: 'increment', hello_world: 'hello', increment: 'increment',
};

export function rows(metric: Metric) {
  if (metric === 'rebuild') {
    return Object.entries(ms).map(([key, values]) => ({ name: names[key as Case], values }));
  }
  const label = (key: string) => key.replace(/^examples\//, 'OZ / ');
  if (metric === 'modules' || metric === 'core') {
    const field = metric === 'modules' ? 'full' : 'core';
    return Object.entries(status.artifacts).map(([key, row]) => ({ name: label(key), values: row[field] }));
  }
  if (metric === 'lines') {
    return Object.entries(status.lines).map(([key, values]) => ({ name: label(key), values }));
  }
  const stellar = Object.entries(data.operations).flatMap(([key, calls]) =>
    Object.entries(calls).map(([op, stats]) => ({
      name: `${names[key as Case]} · ${op === 'last' ? last[key as keyof typeof last] : op}`,
      values: stats[metric],
    }))
  );
  const blend = metric === 'cpu' ? status.blendCpu : metric === 'memory' ? status.blendMemory : {};
  const native = metric === 'cpu' ? Object.entries(status.nativeCpu).map(([key, values]) => ({
    name: label(key) + ' · worst ratio', values,
  })) : [];
  return [...stellar, ...Object.entries<number[]>(blend).map(([name, values]) => ({name, values})), ...native];
}
