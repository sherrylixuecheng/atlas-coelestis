<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Third-Party Notices and Attributions

All source code in this repository is licensed under **Apache-2.0** (`LICENSE`), and
the manuscript, figures, and documentation are licensed under **CC-BY-4.0** (`LICENSE-PAPER`).

## Upstream Scientific Literature & External Tooling

| Component | Author / Maintainer | License / Reference | Role in This Repository |
| --- | --- | --- | --- |
| Lean 4.35.0 & `lake comparator` | Lean FRO / Palomar | Apache-2.0 | Primary + 6-kernel formal verification (`lean`, `leanchecker`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) |
| Eshkol v1.3.6-evolve | Tsotchke / Eshkol Project | MIT | Exact forward-mode AD over dual numbers confirming genus-0 `MCISQLS(7)` tangent flatness |
| Moonlab (`libquantumsim`) | Tsotchke / Moonlab | MIT | 9-qubit statevector verification of `MCISQLS(8)` tripartite 1-uniformity (`S = 3.0` bits) |
| QGTL & QRNG methodologies | Tsotchke / QGTL & QRNG | MIT | Fubini-Study quantum geometric tensor verification (`g_tt = 4/(2t^2 - t + 1)^2`) & CHSH-certified adversarial mutation fuzzing |
| CaDiCaL 1.9.5 (`python-sat`) | Armin Biere et al. / PySAT | MIT | DRAT UNSAT certificate generation for `MCOQLS` Construction 3.2 obstructions |
| SymPy, mpmath, NumPy, Matplotlib | SciPy / SymPy communities | BSD-3-Clause | Independent symbolic, 100-digit arbitrary-precision, and vector PDF figure pipeline |
| `arXiv:2607.19969v2` | Yuyuan Zhang, Mingzhen Lv, Haitao Cao (2026) | arXiv preprint | Open Table 6 QLS cardinality spectrum targets (`v = 7, 9, 11, 23`) & punctured array framework |
| `arXiv:2608.12607v1` | Aishwarya P. Das, Durgesh Kumar (2026) | arXiv preprint | Resolution of the order `v = 6`, cardinality `29` QLS gap |
| `arXiv:2609.24653v1` | Yiwen Zhang, Haitao Cao (2026) | arXiv preprint | Symmetric QLS with maximal cardinality (`MCISQLS(n)`) `n ≡ 2 (mod 4)` frontier |
| `arXiv:2609.29070v1` | Mingzhen Lv, Yuyuan Zhang, Haitao Cao (2026) | arXiv preprint | Orthogonal QLS with maximal cardinality from full-rank factorizations (Construction 3.2) |
