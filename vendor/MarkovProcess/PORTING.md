# MarkovProcess port record

- **Upstream:** https://github.com/scottnarmstrong/MarkovProcess
- **Commit:** `2486404169c10c774164626503aba4ed7c1f0da5`
- **License:** Apache-2.0 (see `LICENSE`)
- **Upstream toolchain:** `leanprover/lean4:v4.35.0`
- **Atlas toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Selection:** the transitive import closure of `MarkovProcess.Main`, 100 Lean modules.
- **Excluded:** the upstream umbrella root, `Audit/`, `docs/`, `Examples/`, `Parameterized/`, and the optional `Killed/` modules.
- **Porting edits:** five compatibility file edits for Atlas Mathlib v4.37.0-rc2:
  - `MarkovProcess/FiniteTime/FiniteProductStoneWeierstrass.lean` and
    `MarkovProcess/FiniteTime/FiniteProductCompactSupportApproximation.lean` use
    `C₀.toContinuousMap` where the upstream v4.35 source used a direct coercion to `C(α, ℝ)`.
  - `MarkovProcess/FiniteTime/FiniteProductCoordinateNormalForm.lean` uses
    `C₀.toContinuousMap` in the coordinate-product normal form and its membership proof.
  - `MarkovProcess/Kernel/PositiveC0OperatorMeasure.lean` constructs the `C₀` value from
    `toContinuousMap` and `hasCompactSupport.is_zero_at_infty`.
  - `MarkovProcess/Restart/RationalRestart.lean` makes the pointwise function equality explicit
    and closes the measurable-set membership with `Iff.of_eq (congrArg (· ∈ A) hEq)`, preserving the upstream argument under the
    v4.37 elaborator.
  These are API-compatibility edits only. The theorem statements and proof strategy are unchanged.

The selected closure supplies the continuous-path Feller Markov-process construction, finite-dimensional marginals, Kolmogorov regularity interface, Feller continuity, stopping-time restart, and strong Markov API. It does not include the upstream comparator challenge or model-specific PDE developments.
