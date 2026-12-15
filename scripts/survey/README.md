# Incremental GitHub census monitor · 增量检查

建议每周查看新发布的仓库和已知库的版本变化，每月做一次[全量普查](README-sweep.md)。
目录更新后可以离线刷新。三者都不自动入库，当前未安装定时任务。

`monitor.py` is a local, read-only discovery aid. It compares public, non-fork Lean repositories returned by GitHub repository search with `census/survey/search-hits.csv`, and compares latest releases of repositories in `census/survey/inventory.csv` and the live `census/libraries.toml` with the previous successful run. Its JSON report is a review queue only: it does not add catalogue entries, import code, or change CI.

The two CSV files are the census baseline. Unresolved URLs in the inventory need manual follow-up. Search hits are noisy. Check the scientific scope of each lead, including quantum computing within physics. Preserve the CSV headers and update the baseline through the survey review process. The monitor keeps its successful-run state and latest report under ignored `build/` by default; both paths can be overridden so scheduled runs can store them elsewhere.

## Run

Python 3.11+ and authenticated GitHub CLI are required. Run from any directory:

```sh
python3 /path/to/atlas-coelestis/scripts/survey/monitor.py
```

For an isolated state/report location:

```sh
python3 scripts/survey/monitor.py --state /path/to/state.json --output /path/to/report.json
```

Exit status is nonzero on API, state, or baseline errors. API failures abort before either output is written. Search uses the distinct query terms recorded in the baseline CSV and checks the 1,000-result cap for each term; a capped query stops the run instead of silently omitting results. Latest releases are fetched with `gh api graphql` in batches of 20, so install and authenticate GitHub CLI (`gh auth login`). Known libraries are checked even when search does not return them. The report compares their release tag against the baseline URL on the first run, then against saved state; missing releases do not erase the last observed tag.

## Local scheduling

A weekly release check and a monthly [full survey](README-sweep.md) are
suggested once the process is frozen. Neither is scheduled by this repository.
The monitor writes `build/survey-monitor-latest.json` and keeps its independent
baseline in `build/survey-monitor-state.json`. Retain the state file between
checks. A successful monitor run does not advance the full survey baseline.

Keep credentials in GitHub CLI's protected credential store or the user's protected environment rather than committing them. Review the report manually before changing the census. This monitor intentionally has no automatic imports or scheduled CI workflow.

## Importing selected results

After [screening the public inventory](README-sweep.md), use the
[Python admission workflow](ADMISSION.md) to prepare a reviewable patch,
verify selected declarations, and explicitly apply an unchanged upstream import.
