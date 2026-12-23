#!/usr/bin/env bash
# Create or update the one Vergo comment on a pull request. A comment is an
# extra, so a failure here is a warning.
set -euo pipefail

if [ "$GITHUB_EVENT_NAME" != pull_request ]; then
  echo "This is not a pull request, so there is nothing to comment on."
  exit 0
fi
if [ "$FROM" != "$GITHUB_REPOSITORY" ]; then
  echo "::notice title=Vergo::GitHub gives a pull request from a fork no write access, so there is no comment. The job summary has the result."
  exit 0
fi
if [ -z "$SUMMARY" ]; then
  echo "Vergo wrote no summary, so there is nothing to post."
  exit 0
fi

mark='<!-- vergo-action -->'
comments="repos/$GITHUB_REPOSITORY/issues/$NUMBER/comments"
post() {
  # Only a comment by a bot can be an earlier one of ours. Anyone can write
  # the mark.
  ids=$(gh api --paginate "$comments?per_page=100" \
    --jq ".[] | select(.user.type == \"Bot\" and (.body | startswith(\"$mark\"))) | .id") || return 1
  id=${ids%%$'\n'*}
  if [ -n "$id" ]; then
    set -- -X PATCH "repos/$GITHUB_REPOSITORY/issues/comments/$id"
  else
    set -- -X POST "$comments"
  fi
  printf '%s\n%s\n' "$mark" "$SUMMARY" | gh api "$@" -F body=@- --silent
}
if ! post; then
  echo "::warning title=Vergo::The comment could not be posted. Check that this job has the permission pull-requests: write. The job summary has the result."
fi
