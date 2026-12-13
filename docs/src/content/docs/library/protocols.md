---
title: Price feeds and governance
---

## Reflector

`examples/reflector/pulse.soro` exposes public prices. `beam.soro` adds paid
access for individual consumers. Both use the same oracle fragment. It stores
milliseconds, returns seconds and records the last 256 update periods in a
32-byte mask per asset. The update mask selects which assets have entries in
the compact price vector.

```soro api=reflector/oracle
```

## Soroban Governor

`examples/governor/governor.soro` schedules a vote snapshot with a separate
voting contract. After voting closes, executable proposals must wait for
the configured timelock. A call proposal carries its authorization tree so
that a nested invocation can spend treasury funds.

`votes.soro` implements transferable voting tokens. `admin_votes.soro`
supports clawback instead of transfers. Both use the administrator fragment.

```soro api=governor/admin
```

`bonding.soro` issues voting units for deposits and distributes emissions.
All three contracts share delegation and checkpoint logic. A checkpoint
packs the ledger sequence and voting units into a single `u128`, reserving
the high 32 bits for the sequence.

```soro api=governor/voting
```

```soro api=governor/checkpoints
```
