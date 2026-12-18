#!/bin/bash
set -euo pipefail
[[ $1 =~ ^[1-6]$ ]]
name=soro-local-$1
api=repos/tomerweller/sorolang/actions

cleanup() {
    podman rm --force --ignore "$name"
    if [[ -f $name.id ]]; then
        id=$(<"$name.id")
        [[ $id =~ ^[0-9]+$ ]]
        # GitHub removes completed JIT runners. Retire an interrupted listener, too.
        if gh api "$api/runners" --jq '.runners[].id' | grep -Fx "$id" >/dev/null; then
            gh api -X DELETE "$api/runners/$id"
        fi
        rm "$name.id"
    fi
}

cleanup
if [[ ${2:-} == cleanup ]]; then exit; fi
[[ $(gh api "$api/permissions/fork-pr-contributor-approval" --jq .approval_policy) == all_external_contributors ]]
image=localhost/soro-runner:2.339.1
podman image exists "$image"

# Keep the admin credential on the host. Pass only the single-use configuration
# via stdin, never the command line, container metadata or a file.
gh api "$api/runners/generate-jitconfig" -f name="$name" -F runner_group_id=1 \
    -f 'labels[]=self-hosted' -f 'labels[]=linux' -f 'labels[]=x64' -f 'labels[]=soro-local' \
    -f work_folder=_work | python3 -c '
import json, pathlib, sys
config = json.load(sys.stdin)
pathlib.Path(sys.argv[1]).write_text(str(config["runner"]["id"]))
print(config["encoded_jit_config"])
' "$name.id" | podman run --name "$name" --pull=never --rm -i \
    --network=pasta:-m,1500 --cap-drop=ALL --security-opt=no-new-privileges \
    --http-proxy=false --sdnotify=ignore \
    --cpus=5 --memory=9g --pids-limit=1024 --log-driver=none \
    --env CARGO_BUILD_JOBS=5 "$image"
