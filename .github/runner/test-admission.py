"""Exercise the installed hook and PID 1 without registering with GitHub."""
import json
import subprocess

IMAGE = "localhost/soro-runner:2.339.1"
OWNER = "tomerweller"
REPO = OWNER + "/sorolang"

# Emulate a worker that ignores the hook result and runs an unconditional step.
FIXTURE = """
set -eu
cd /tmp
test ! -e event
test ! -e /run/podman/podman.sock
test ! -e /var/run/docker.sock
mkdir bin
cat > bin/Runner.Listener <<'EOF'
#!/bin/bash
echo "$PAYLOAD" > "$GITHUB_EVENT_PATH"
bash -e "$ACTIONS_RUNNER_HOOK_JOB_STARTED" || :
echo unconditional-step
EOF
chmod +x bin/Runner.Listener
exec bash /opt/start.sh
"""


def check(event, allow, *, actor=OWNER, head=REPO, author=OWNER, branch="main"):
    payload = {"pull_request": {"head": {"repo": {"full_name": head}},
                                "user": {"login": author}, "base": {"ref": branch}}}
    result = subprocess.run([
        "podman", "run", "--rm", "-i", "--network=none", "--cap-drop=ALL",
        "--security-opt=no-new-privileges", "--entrypoint=bash",
        "-e", f"GITHUB_REPOSITORY={REPO}", "-e", f"GITHUB_ACTOR={actor}",
        "-e", f"GITHUB_EVENT_NAME={event}", "-e", f"GITHUB_REF=refs/heads/{branch}",
        "-e", "GITHUB_EVENT_PATH=/tmp/event", "-e", f"PAYLOAD={json.dumps(payload)}",
        IMAGE, "-c", FIXTURE,
    ], input="fixture\n", text=True, capture_output=True, timeout=15)
    assert result.returncode == (0 if allow else 1), result
    assert ("unconditional-step" in result.stdout) == allow, result
    assert ("refused" in result.stdout) != allow, result


check("pull_request", True)
check("push", True)
check("workflow_dispatch", True)
check("pull_request", False, head="outside/sorolang")
check("pull_request", False, author="outside")
check("pull_request", False, actor="outside")
check("pull_request", False, branch="other")
check("pull_request_target", False)
check("workflow_dispatch", False, branch="other")
