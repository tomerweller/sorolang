# Runner-admin hook, baked into the image. A failing step alone would still
# allow steps with if: always(); terminate the entire container on denial.
set -eu
deny() {
    echo "Local runner refused this event"
    if grep -Fxzq /opt/start.sh /proc/1/cmdline; then
        kill -USR1 1 || :
    fi
    # Never return control to a worker, even while PID 1 is shutting down.
    kill -STOP "$$"
}
trap deny EXIT
[[ $GITHUB_REPOSITORY == tomerweller/sorolang && $GITHUB_ACTOR == tomerweller ]]
case "$GITHUB_EVENT_NAME" in
    pull_request)
        jq -e '.pull_request.head.repo.full_name == "tomerweller/sorolang"
            and .pull_request.user.login == "tomerweller"
            and .pull_request.base.ref == "main"' "$GITHUB_EVENT_PATH" >/dev/null
        ;;
    push|workflow_dispatch) [[ $GITHUB_REF == refs/heads/main ]] ;;
    *) exit 1 ;;
esac
trap - EXIT
