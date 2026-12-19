# GaugeGapLean

[Fixed upstream commit](https://github.com/XioAISolutions/gaugegap-foundry/tree/8e558e30f240bd8f6972f0ced69dfca4df2781df), Apache-2.0.
No GitHub Release was identified for the selection. The upstream LICENSE
contains the copyright and Apache-2.0 notice. The retained CITATION.cff
credits Xio AI Solutions and identifies the same license. LICENSE-APACHE-2.0
contains the complete standard text referenced by the upstream notice.

The Lean modules keep their paths below the original `formal/lean/` prefix.

- `GaugeGapLean/AnomalyForge/Defs.lean`
- `GaugeGapLean/AnomalyForge/Statements.lean`
- `GaugeGapLean/AnomalyForge/Proofs.lean`

The license notice and citation file come from the repository root.

All three Lean modules are unchanged. The source pins Lean and Mathlib v4.11.0.
Atlas builds them with its own Lean and Mathlib v4.37.0-rc2. The upstream
Lake configuration and scripts are outside the selected module closure.

PP-12.5 and PP-12.6 select `a04_uniqueness` and `a13_mainTheorem` only.
Both take the three Yukawa charge relations and the vanishing SU(2)²U(1) and
mixed gravitational coefficients as hypotheses, with zero right-handed-neutrino
hypercharge. The first gives division-free relations. A fixed Higgs hypercharge
determines the individual charges for nonzero n. The other proves four specified
rational coefficients vanish. The parameter n is rational throughout the Lean
encoding. The remaining declarations in the retained module are unindexed.
The selection covers algebraic anomaly coefficients. Derivation from gauge
representations and triangle diagrams, SU(3)³, global anomalies and any
Yang–Mills mass gap are outside its scope. Human scientific review is pending.
