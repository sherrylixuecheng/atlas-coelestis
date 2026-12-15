# Third-Party Notices (`THIRD_PARTY_NOTICES.md`)

`quadirectional-topological-conduit` vendors two unmodified MIT-licensed scientific computing libraries inside `third_party/` for exact offline reproducibility, and invokes standard open-source toolchains listed below.

---

## 1. Vendored MIT Libraries (Included in `third_party/`)

### Tsotchke Moonlab (`third_party/moonlab/`)
- **Files:** `third_party/moonlab/moonlab.js`, `third_party/moonlab/moonlab.wasm` (v1.2.1)
- **License:** MIT License
- **Attribution:** Tsotchke / Moonlab Quantum Simulator (`https://github.com/tsotchke/moonlab`)
- **Modifications:** None (unmodified vendored snapshot; checksummed in `MANIFEST.sha256`).

### Tsotchke QGTL (`third_party/qgtl/`)
- **Files:** `third_party/qgtl/differential_geometry.h`, `third_party/qgtl/differential_geometry.c`, plus minimal local BLAS header shim `third_party/qgtl/stub/cblas.h`
- **License:** MIT License
- **Attribution:** Tsotchke / Quantum Geometric Tensor Library (`https://github.com/tsotchke/qgtl`)
- **Modifications:** `differential_geometry.h` and `differential_geometry.c` are unmodified vendored files; `stub/cblas.h` is an Apache-2.0 minimal C11 header stub providing the `cblas_zdotc_sub` symbol when compiling without OpenBLAS.

---

## 2. External Build & Verification Toolchains (Not Vendored)

- **Lean 4 (`v4.35.0`):** Apache-2.0 (`lean`, `lake`, `leanchecker`, `leanchecker-paranoid`, `leanexport`)
- **Independent Rust Lean Typecheckers:** `con-leche`, `con-ron`, `nanoda_bin` (MIT / Apache-2.0)
- **GCC / G++ / GNU Binutils (`16.1.0`):** GPL-3.0-with-GCC-exception
- **LLVM Clang (`21.x`):** Apache-2.0-with-LLVM-exception
- **Rust (`1.94.1`):** MIT / Apache-2.0
- **Zig (`0.17.1`):** MIT
- **Eshkol Compiler:** MIT / Apache-2.0
- **Node.js (`v25.8.2`):** MIT
- **Python (`3.13`), `uv`, `pytest`, `matplotlib`, `numpy`, `pymupdf`, `pyyaml`, `jsonschema`:** PSF / MIT / BSD / AGPL-optional (PyMuPDF used strictly offline as a developer PDF-to-PNG inspection tool, not distributed in repository code)
- **Tectonic (`0.17.0`):** MIT
