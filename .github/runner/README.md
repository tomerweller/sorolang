# Soro Actions runners

CI, Soro Reference and PageBook use `soro-local` for owner pushes and
dispatches on `main`, and owner-triggered, owner-authored PRs from this
repository to `main`. Other jobs use `ubuntu-latest`, including fork PRs
after approval. Both routes use the same jobs, path filters and required
checks (`test`, `proofs`, `differential`, `reference`).

## Trust boundary

* A [pull request](https://docs.github.com/actions/reference/workflows-and-actions/events-that-trigger-workflows#pull_request)
  can change its workflow and request a runner directly. Labels and the
  routing expression are **not access controls**. Keep Settings → Actions →
  General → Fork pull request workflows on **Require approval for all outside
  collaborators**. Before approving, review the workflow diff, including
  reusable workflows. Never approve a fork targeting local runners. Ask for
  a hosted-only revision instead. Don't copy unreviewed code to owner branches.
* The launcher requires `all_external_contributors` from GitHub before each
  registration. The image's [administrator hook](admit.sh) checks GitHub's
  event context before workflow steps, including checkout. Denial stops the
  entire container, including `always()` steps. The runner can download action
  definitions before this hook. Only deploy images and host scripts from a
  reviewed checkout; a PR cannot update the running service.
* Each job has a fresh rootless Podman container, private work tree, home and
  temp directories, no host volumes or engine socket. Only the host runs `gh`;
  a single-job JIT configuration goes over stdin. Checkout doesn't persist
  credentials. GitHub still issues job tokens, caches and artifacts. Trust the
  owner, reviewed code, dependencies, Actions service and container runtime:
  containers share the host kernel and have outbound network access. Keep
  secrets out of caches. Stop the pool if that trust or approval policy changes.

## Install or update

Use Linux x64, rootless Podman with pasta and cgroup v2, Python 3, Bash, user systemd
and a host `gh` login with repository admin access. Enable lingering for boot
startup (`loginctl enable-linger "$USER"`). From the repository root:

```bash
api=repos/tomerweller/sorolang/actions
gh api "$api/permissions/fork-pr-contributor-approval" --jq .approval_policy
gh api "$api/runs?status=action_required" --jq .total_count
# Confirm all_external_contributors and review any pending runs first.
podman build -t localhost/soro-runner:2.339.1 .github/runner
python3 .github/runner/test-admission.py
install -d -m 700 ~/.local/share/soro-runner
install -m 600 .github/runner/launch.sh ~/.local/share/soro-runner/
install -Dm 600 .github/runner/soro-runner@.service ~/.config/systemd/user/soro-runner@.service
systemctl --user daemon-reload
systemctl --user enable --now soro-runner@{1..6}.service
gh api "$api/runners" --jq '.runners[] | [.name,.status,.busy,[.labels[].name]]'
```

Expect `self-hosted`, `linux`, `x64`, `soro-local`. The image pins Actions
Runner 2.339.1 by SHA-256, Python 3.12.16 and Rust 1.95.0 with `wasm32v1-none`, clippy and
rustfmt. Workflows provision Node 24, Java 21, Stellar CLI 30.0.1, wasm-tools
1.264.0, Certora 8.22.0-soro.4, Z3 4.13.4, cvc5 1.5.0 and rustfilt 0.2.1 as needed.
Update the runner version, digest and image tags together before GitHub's
runner update deadline. Rerun the hook tests and restart idle units.

## Operation

Six slots each allow five logical CPUs and 9 GiB on a 16-core, 32-thread host.
These are ceilings, not reservations. Check available memory and swap activity
before expanding a pool: six simultaneous peaks could use 54 GiB. The launcher
sets five Cargo build jobs. Rust tests and Rayon default to three threads.
The two token proofs use four JVM processors each. Each token job has
40 minutes, including a 25-minute prover watchdog. The controls
run serially within a 60-minute job to limit concurrent JVM memory during
the settlement checks. The remaining locked contracts have 25 minutes.
PRs restore caches from `main` and skip uploads because a PR cache is
visible only to reruns on its merge ref. A cold rerun may rebuild dependencies.
The test job on `main` populates the debug Cargo cache shared by all proof
suites, even when the push reuses PR proof results. When proofs run on `main`,
only `pausable` saves the prover tools on a miss. Cache saves run
after required checks and artifact uploads. They are optional, with at most
five minutes of step timeouts per job. When less than seven minutes remain
on the job clock, CI skips the saves to leave time for cleanup. The launcher sets
pasta's MTU to 1500 for the host uplink.

Use `journalctl --user -u soro-runner@1` for listener logs. On completion,
cancellation or timeout, Podman removes the container and systemd starts a
fresh registration. `systemctl --user stop soro-runner@{1..6}.service`
also retires idle registrations; use `start` to resume or `disable --now`
to decommission. Stop only idle slots unless interrupting work intentionally.
For an outage, `gh variable set SORO_HOSTED --body true` routes **new**
runs to GitHub. Cancel queued runs and trigger fresh events; remove the
override with `gh variable delete SORO_HOSTED` after recovery.

At rollout the API confirmed `all_external_contributors` and no pending
approval runs. The offline test uses the production hook and PID 1 with
synthetic owner and fork events and an unconditional follow-up step.
This tests denial locally; a live outside-account fork was not exercised.
