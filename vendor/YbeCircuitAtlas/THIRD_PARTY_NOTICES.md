# Third-Party Notices & Attribution (`THIRD_PARTY_NOTICES.md`)

`ybe-perfect-tensor-atlas` vendors one unmodified third-party binary artifact and relies on open-source toolchains and libraries listed below.

## 1. Vendored Third-Party Artifact
- **Tsotchke Moonlab WebAssembly Runtime** (`third_party/moonlab/moonlab.wasm`, `third_party/moonlab/moonlab.js`)
  - Upstream source: [tsotchke/quantum_simulator](https://github.com/tsotchke/quantum_simulator)
  - License: MIT License (see `third_party/moonlab/LICENSE` and `third_party/moonlab/PROVENANCE.md`)
  - Integrity: Unmodified upstream bytes; SHA-256 digests pinned and verified before execution in `scripts/replay_moonlab_wasm.mjs`:
    - `moonlab.js`: `40d9ba95c0de395c43dbeaf4ee88e44f48abd4020d0cbe0bbd42aff9074e528a`
    - `moonlab.wasm`: `96eadbd927e77dbb6d2d6155c43f6440a8030a226b91c5b17d90ff890cfd0950`

## 2. Build & Verification Toolchains (Not Vendored)
- **Lean 4.35.0** & **Lake** — Apache-2.0 (leanprover/lean4); includes `leanchecker`, `leanchecker-paranoid`, `leanexport`, `cadical` (MIT), `con-leche`, `con-ron`, and `nanoda_bin` (Apache-2.0/MIT).
- **Rust 1.94.1** — Dual MIT / Apache-2.0; zero external crates in `rust/Cargo.toml`!
- **Zig 0.17.1** — MIT License (ziglang/zig); zero external packages in `zig/ybe_search.zig`!
- **Tectonic 0.17.0** — MIT License (tectonic-typesetting/tectonic).
- **Python Scientific Stack** (`requirements-lock.txt`): NumPy (BSD-3-Clause), Matplotlib (PSF-based), PyPDFium2 (Apache-2.0/BSD-3-Clause), pytest (MIT), Hypothesis (MPL-2.0), PyYAML (MIT), jsonschema (MIT).

## 3. Vendored Build Standard Schema & Audit Script
- `repo-standard.schema.json`, `scripts/audit-checks.tsv`, and `scripts/Audit-Repo.ps1` (patched for absolute path resolution on Windows bracketed paths) are derived from the **Build Standard for LLMs v1.2.0** template.
