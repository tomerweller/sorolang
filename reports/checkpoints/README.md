# Unvalidated compiler verification experiments

Compiler verification is paused. The integrated proof work ends at
`10b0bdd`; the progress report is from `4b12d2d`. These additional
snapshots are outside the proof registry and do not establish coverage.

- `LockAmount.lean` and `LockAmountView.lean.in` were in progress in
  `lean/` on top of `10b0bdd` when work stopped.
- `governor-subcall.patch` preserves `e2cbcab` against `9adf53b`. It predates
  the revised proof architecture. To reproduce the snapshot, use
  `git apply --unidiff-zero` with this patch in a checkout of `9adf53b`.
