"""Report the CI run that owns the Lean proof audit for this exact revision."""

import json
import os
from pathlib import Path
import time
from urllib.error import URLError
from urllib.parse import urlencode
from urllib.request import urlopen


def main() -> None:
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pull = event.get("pull_request")
    revision = pull["head"]["sha"] if pull else os.environ["GITHUB_SHA"]
    branch = pull["head"]["ref"] if pull else os.environ["GITHUB_REF_NAME"]
    repository = os.environ["GITHUB_REPOSITORY"]
    query = {"head_sha": revision, "branch": branch}
    if os.environ["GITHUB_EVENT_NAME"] in {"pull_request", "push"}:
        query["event"] = os.environ["GITHUB_EVENT_NAME"]
    url = (
        f"{os.environ['GITHUB_API_URL']}/repos/{repository}/actions/workflows/ci.yml/runs"
        f"?{urlencode(query)}"
    )
    deadline = time.monotonic() + 35 * 60
    while time.monotonic() < deadline:
        try:
            with urlopen(url, timeout=15) as response:
                runs = json.load(response)["workflow_runs"]
        except URLError as exc:
            print(f"Waiting for CI status: {exc}", flush=True)
        else:
            for run in runs:
                if run["head_sha"] != revision or run["head_branch"] != branch:
                    continue
                if pull and run["head_repository"]["id"] != pull["head"]["repo"]["id"]:
                    continue
                if run["status"] == "completed":
                    print(f'Bazel CI for {revision}: {run["conclusion"]} ({run["html_url"]})')
                    if run["conclusion"] != "success":
                        raise SystemExit(1)
                    return
                break
        time.sleep(45)
    raise SystemExit(f"Timed out waiting for Bazel CI at {revision}")


if __name__ == "__main__":
    main()
