# Requirements and setup

`scripts/doctor.sh` checks everything in the first table and prints what is missing.

## What you need

| Requirement | Version | Used for |
|---|---|---|
| [elan](https://github.com/leanprover/elan) (Lean version manager) | any recent | installs the Lean toolchain named in `lean-toolchain` |
| Lean | `v4.37.0-rc2`, from `lean-toolchain`; elan picks it up | building `Coelestis`, its tests and the vendored FormalChem |
| Mathlib | `v4.37.0-rc2` (commit `0c200c9b`), pinned in `lakefile.toml` and `lake-manifest.json` | fetched by `lake`; never install it by hand |
| git | any | `lake` fetches Mathlib and its dependencies with git |
| Python | **3.11 or later**, standard library only | catalogue checker, knowledge graph, census, star-map export, comparator driver |
| Disk | about 12 GB free | `.lake/`: the Mathlib cache plus the build of the vendored FormalChem |
| bubblewrap (`bwrap`) | Linux only, optional | sandbox for `lake comparator` when admitting proofs; CI installs it |

The scripts use no third-party Python packages, so there is nothing to `pip install`.
`requirements.txt` exists only to say so. Python 3.11 is the minimum because the scripts use `tomllib`.

Nothing else is required. The star map in `site/` is static HTML and needs only a browser and,
for local viewing, `python3 -m http.server`. See the [star map guide](../site/README.md) for local preview and the optional compressed build, which also uses `cwebp`.

## First setup

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # once per machine; see the elan README
git clone <this repository> atlas-coelestis && cd atlas-coelestis
scripts/doctor.sh
lake exe cache get        # prebuilt Mathlib; skips hours of compiling
lake build                # Coelestis, CoelestisTest and the 721 vendored FormalChem files
scripts/check.sh          # catalogue, graph, census, sky.json: seconds
```

The first `lake build` compiles FormalChem from source and can take hours on a laptop. Later builds
are incremental. If Mathlib starts compiling from source, stop it and run `lake exe cache get` again.

## Checks and their requirements

| Command | Needs | Checks |
|---|---|---|
| `scripts/check.sh` | Python | the catalogue schema; theory links (no cycles, no unknown ids); regenerates `site/sky.json`, the census and the library list |
| `scripts/check.sh --lean` | Python, Lean, Linux with `bwrap` | the above, plus a full build with no `sorry` or `axiom`, the statement library, and `lake comparator` on every proved entry |
| `scripts/check.sh --lean --no-sandbox` | Python, Lean | the same on macOS; comparator runs without its sandbox, so its statement, axiom and kernel checks still apply |
| `python3 scripts/check_catalog.py --lean-dft <checkout>` | a lean_dft checkout | that every `lean_dft:` source in the catalogue names an existing module |

CI (`.github/workflows/ci.yml`) runs on Ubuntu with the same versions. It runs `scripts/check.sh`, the
build with its `sorry` and `axiom` checks, and comparator in a separate sandboxed job.

## Changing versions

Lean and Mathlib move together and only as a separate task. Edit `lean-toolchain` and the Mathlib
`rev` in `lakefile.toml`, run `lake update mathlib`, rebuild, and record any changes to vendored code
in its `PORTING.md`.
