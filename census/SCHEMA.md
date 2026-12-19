# Census format

`census/raw/<area>.json` holds one survey area each (`chemistry`, `quantum`, `classical`, and
`materials_sweep` for materials plus a cross-cutting sweep). `scripts/build_census.py` merges them into `census/sources.json` and
`docs/generated/census.md`; never edit those two by hand.

Each raw file:

```json
{
  "area": "...", "searched": "date, queries and sources used",
  "entries": [{
    "name": "repo or project", "url": "https://...",
    "kind": "library | paper-artifact | benchmark | mathlib-area | lean3",
    "license": "Apache-2.0 | MIT | none | unknown", "lean_version": "from lean-toolchain or unknown",
    "last_push": "YYYY-MM-DD or unknown", "size": "files / lines or unknown", "sorry": "0 | N | unchecked",
    "directions": [{"n": 43, "items": ["Bloch theorem (proved)", "..."]}],
    "paper": "verified DOI or arXiv id, or null",
    "evidence": ["URLs or paths actually read"],
    "notes": "importability, caveats, README claims vs source"
  }],
  "gaps": [{"n": 35, "note": "what was looked for and not found"}]
}
```

Rules used by the surveys: theory libraries come first and problem sets are `kind = "benchmark"`; nothing
is cloned or built, so depth comes from source files, docstrings and READMEs and says which; every
paper is verified through an API or marked `[UNVERIFIED]`; licence `none` means the code cannot be
imported without permission. Every direction of an area appears in an entry or in `gaps`.

The first census (2026-12-12) was run as four parallel surveys with the shared brief kept in this format.

## Import list

`census/libraries.toml` is the hand-curated import list: one `[[library]]` per repository with `id`
(the prefix used in a catalogue `from`), `name`, `repo`, `license`, `pin` (upstream Lean version),
`directions`, `covers`, `tier` (0 in use, 1 import next, 2 later, 3 selective or reference), `plan`
(`require | vendored | porting | port | dependency | reference | blocked`), `census` (the URL of the
`sources.json` entry the facts come from), optional `note`, and `commit`: the full upstream commit
copied into `vendor/`, required for `vendored` and `porting` and recorded nowhere else (a `require`d
library's commit is in `lake-manifest.json`). `scripts/build_census.py` checks it and
renders `docs/generated/libraries.md`.

## Public release surveys

[The December 2026 release survey](survey/README.md) keeps discovery records apart
from the curated inputs. A search hit, a static scan and a successful upstream
job do not authorize a `from` link. Record only the physical statements actually
checked in a local build. Cite unchanged imports through the original library.

For recurring discovery, the [monitor](../scripts/survey/README-sweep.md#release-monitor) checks
changes in repositories and releases. The [sweep](../scripts/survey/README-sweep.md)
supports offline `--refresh` and a new public `--full` scan. No schedule is installed. Review shortlisted declarations against
their sources and existing entries before using the
[admission workflow](../scripts/survey/ADMISSION.md) to prepare, verify and
explicitly apply an import. Record scientific review separately.
