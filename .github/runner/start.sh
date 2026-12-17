set -eu
# PID 1 exits on a policy denial, destroying the entire job namespace.
trap 'exit 1' USR1
trap 'exit 0' TERM INT
read -r ACTIONS_RUNNER_INPUT_JITCONFIG
export ACTIONS_RUNNER_INPUT_JITCONFIG
./bin/Runner.Listener run &
unset ACTIONS_RUNNER_INPUT_JITCONFIG
wait "$!"
