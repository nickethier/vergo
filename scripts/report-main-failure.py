#!/usr/bin/env python3
"""Open an issue for a workflow run that failed on main.

Usage: report-main-failure.py [-n] RUN_ID

It opens one issue per failed job and step, and adds a comment if that issue is
open already. With -n it only prints them. It needs gh and GITHUB_REPOSITORY.
"""
import json
import os
import re
import subprocess
import sys

LABEL = "main-failure"
REPOSITORY = os.environ.get("GITHUB_REPOSITORY", "nickethier/vergo")
# Lines of a log that name what failed.
TELLING = re.compile(
    r"^(FAIL\b|\s*--- FAIL|WRONG|panic: |## Wrong model|Functions with it: |"
    r"(rule|mod)bench: |##\[error\](?!Process completed))"
)


def gh(*args, data=None):
    return subprocess.run(
        ["gh", *args], input=data, check=True, capture_output=True, text=True
    ).stdout


def api(path):
    return json.loads(gh("api", f"repos/{REPOSITORY}/{path}"))


def timed_out(job):
    """Tell a job that reached its time limit from one that somebody stopped."""
    notes = api(f"check-runs/{job['id']}/annotations")
    return any("maximum execution time" in (n["message"] or "") for n in notes)


def failed_jobs(run):
    found = []
    for page in range(1, 11):
        jobs = api(f"actions/runs/{run['id']}/jobs?per_page=100&page={page}")["jobs"]
        for job in jobs:
            if "allow failure" in job["name"]:
                continue
            if job["conclusion"] in ("failure", "timed_out"):
                found.append(job)
            elif job["conclusion"] == "cancelled" and job["runner_id"] and timed_out(job):
                found.append(job)
        if len(jobs) < 100:
            break
    return found


def titles(run, job):
    # The shards and Go releases of one job share an issue.
    name = re.sub(r" \d+/\d+| \(go [^)]*\)", "", job["name"])
    steps = [s["name"] for s in job["steps"] if s["conclusion"] in ("failure", "timed_out")]
    return [f"{run['name']} fails on main: {name}, {s}"[:250] for s in steps or ["time limit"]]


def key(title):
    """Name the job and step alone. The hunt runs in two workflows."""
    return re.sub(r"^.*? fails on main: (.* / )?", "", title)


def telling_lines(job):
    try:
        log = gh("api", f"repos/{REPOSITORY}/actions/jobs/{job['id']}/logs")
    except subprocess.CalledProcessError:
        return []
    lines = []
    for line in log.splitlines():
        line = re.sub(r"^\S+Z ", "", line)
        if TELLING.match(line) and line not in lines:
            lines.append(line[:300])
    return lines[:20]


def suspects(run):
    """List the commits since the last run of the workflow that passed."""
    runs = api(
        f"actions/workflows/{run['workflow_id']}/runs"
        "?branch=main&status=success&per_page=30"
    )["workflow_runs"]
    good = [r for r in runs if r["event"] != "pull_request" and r["id"] < run["id"]]
    if not good:
        return ["No earlier run passed."]
    base, head = good[0]["head_sha"], run["head_sha"]
    if base == head:
        return [f"An earlier run passed on the same commit, {head[:12]}."]
    compare = api(f"compare/{base}...{head}")
    lines = [
        f"{c['sha'][:12]} {c['commit']['message'].splitlines()[0][:120]}"
        for c in compare["commits"]
        if not c["commit"]["message"].startswith("Refresh the coverage pages")
    ]
    return [f"Commits since {base[:12]}, where it passed:", *lines[-40:]]


def block(lines):
    # In a code block, a name after @ in a commit title notifies nobody.
    return "```text\n" + "\n".join(lines).replace("```", "'''") + "\n```\n"


def main():
    dry = sys.argv[1] == "-n"
    run = api(f"actions/runs/{sys.argv[-1]}")
    reports = {}
    for job in failed_jobs(run):
        for name in titles(run, job):
            reports.setdefault(name, []).append(job)
    if not reports:
        print("No job failed. The run was replaced or stopped, or had no runner.")
        return
    commits = block(suspects(run))
    if not dry:
        gh("label", "create", LABEL, "--repo", REPOSITORY, "--force",
           "--color", "B60205", "--description", "A check fails on main")
    issues = [] if dry else api(f"issues?labels={LABEL}&state=open&per_page=100")
    numbers = {key(i["title"]): i["number"] for i in reversed(issues)}
    for name, jobs in reports.items():
        body = f"[Run {run['id']}]({run['html_url']}) at {run['head_sha'][:12]}\n\n"
        for job in jobs:
            body += f"- [{job['name']}]({job['html_url']})\n"
        lines = [line for job in jobs for line in telling_lines(job)]
        if lines:
            body += "\n" + block(lines[:40])
        body += "\n" + commits
        if key(name) not in numbers:
            body += (
                "\nHow to handle it: [Failures on main]"
                f"(https://github.com/{REPOSITORY}/blob/main/docs/testing-and-ci.md#failures-on-main)\n"
            )
        if dry:
            print(f"# {name}\n\n{body}")
        elif key(name) in numbers:
            gh("api", f"repos/{REPOSITORY}/issues/{numbers[key(name)]}/comments",
               "--input", "-", data=json.dumps({"body": body}))
        else:
            gh("api", f"repos/{REPOSITORY}/issues", "--input", "-",
               data=json.dumps({"title": name, "body": body, "labels": [LABEL]}))


if __name__ == "__main__":
    main()
