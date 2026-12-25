import CoelestisStatements.ChemicalEngineering.GraetzGreenOperator

/-!
# CE-10 · Completeness of the Graetz modes in `L²(0,1)`

Theory. Let `w(r) = r (1 − r²)`. The Graetz eigenfunctions are the regular modes `R_q`
(`graetzMode q`) with `R_q(1) = 0` (`graetzSeries q 1 = 0`). Under the isometry `R ↦ √w · R` from
the weighted space `L²(w)` onto `L²(0,1)` they are the vectors `graetzSymMode q`, eigenvectors of
the compact symmetric operator `graetzOp` (`GraetzGreenOperator`). Completeness says their span
is dense in `L²(0,1)`, that is, the Graetz modes are complete in `L²(w)`.

Setting and assumptions. `HL = L²(0,1)` with Lebesgue measure; no hypotheses beyond those stated
on each theorem. Physical content: every inlet profile of finite weighted energy is a convergent
`L²` superposition of Graetz modes.

Results.
* `graetz_logKernel_inverts`: for `Φ ∈ C^∞` with `Φ(1) = 0` and `x ∈ (0,1]`,
  `∫₀¹ (−log max(x,y)) · (−(y Φ'(y))') dy = Φ(x)` (two integrations by parts).
* `graetzOp_injective`: `graetzOp f = 0 → f = 0`. Every `√w · Φ` with `Φ ∈ C_c^∞(0,1)` lies in
  the range (`graetzOp_testVec`); symmetry and Mathlib's fundamental lemma of the calculus of
  variations (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) finish.
* `graetz_mode_volterra`: `R_q(x) = 1 + q ∫₀ˣ w(s) log(s/x) R_q(s) ds` for `x > 0`.
* `graetzOp_eigenvector_mode` (axis uniqueness): an eigenvector with eigenvalue `μ ≠ 0` is
  `c · √w R_{1/μ}`, and `c · R_{1/μ}(1) = 0`. The eigen-equation becomes the same Volterra
  equation from the axis; the difference is bounded by `M (x/|μ|)ⁿ / n!` for every `n`.
* `graetz_modes_complete`, `graetz_modes_dense`: the span of `{√w R_q : R_q(1) = 0}` has trivial
  orthogonal complement and is dense (spectral theorem `graetzOp_eigenspaces_dense` plus the two
  facts above).

Not covered here. Infinitely many eigenvalues, the expansion of the temperature field in this
`L²` sense and its inlet limit are proved downstream in `GraetzInletLimit`.

Catalogue: CE-10 (propositions CE-10.24 – CE-10.28).
-/

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology SturmLiouville
open scoped ContDiff Interval

/-- The source `−(y Φ'(y))'` whose logarithmic potential is `Φ`. -/
noncomputable def graetzTestSource (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(deriv Φ y + y * deriv (deriv Φ) y)

/-- **The logarithmic kernel inverts `−(y Φ')'`.** -/
theorem graetz_logKernel_inverts {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : Φ 1 = 0) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, graetzLogKernel x y * graetzTestSource Φ y) = Φ x := by
  sorry

/-! ### Injectivity of the Green operator -/

/-- The test vector `−(y Φ')' / √w`. -/
noncomputable def graetzTestVecFun (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  graetzTestSource Φ y / Real.sqrt (graetzRadialWeight y)

theorem graetzTestVecFun_continuous {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hsub : tsupport Φ ⊆ Ioo (0 : ℝ) 1) : Continuous (graetzTestVecFun Φ) := by
  sorry

theorem graetzTestVecFun_hasCompactSupport {Φ : ℝ → ℝ} (hc : HasCompactSupport Φ) :
    HasCompactSupport (graetzTestVecFun Φ) := by
  sorry

/-- The test vector as an element of `L²(0,1)`. -/
noncomputable def graetzTestVec {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ Ioo (0 : ℝ) 1) : HL :=
  ((graetzTestVecFun_continuous hΦ hsub).memLp_of_hasCompactSupport (graetzTestVecFun_hasCompactSupport hc)).toLp

/-- **`graetzOp (−(yΦ')'/√w) = √w · Φ`** for `Φ ∈ C_c^∞(0,1)`. -/
theorem graetzOp_testVec {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ Ioo (0 : ℝ) 1) :
    (graetzOp (graetzTestVec hΦ hc hsub) : ℝ → ℝ) =ᵐ[vol01]
      fun x => Real.sqrt (graetzRadialWeight x) * Φ x := by
  sorry

/-- **The Graetz Green operator is injective.** -/
theorem graetzOp_injective {f : HL} (hf : graetzOp f = 0) : f = 0 := by
  sorry

/-! ### The Volterra form from the axis -/

/-- The Volterra kernel `w(s) · log(s/x)`, written as `(1 − s²)(s log s − s log x)` so that it is
continuous in `s` on all of `ℝ`. -/
noncomputable def graetzVolterraKernel (x s : ℝ) : ℝ :=
  (1 - s ^ 2) * (s * Real.log s - s * Real.log x)

theorem graetzVolterraKernel_continuous (x : ℝ) : Continuous (graetzVolterraKernel x) := by
  sorry

/-- `|w(s) log(s/x)| ≤ x` for `0 ≤ s ≤ x ≤ 1`. -/
theorem graetzVolterraKernel_abs_le {x s : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hs : s ∈ Icc 0 x) :
    |graetzVolterraKernel x s| ≤ x := by
  sorry

/-- **Volterra form of the regular mode**: `R_q(x) = 1 + q ∫₀ˣ w(s) log(s/x) R_q(s) ds`
for `x > 0`. -/
theorem graetz_mode_volterra (q : ℝ) {x : ℝ} (hx : 0 < x) :
    graetzMode q x = 1 + q * ∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * graetzMode q s := by
  sorry

/-! ### Eigenvectors are regular modes (axis uniqueness) -/

/-- **Axis uniqueness: every eigenvector of `graetzOp` with nonzero eigenvalue `μ` is a multiple
of the symmetrized regular mode `√w · R_{1/μ}`, and the multiple vanishes unless `1/μ` is a
Graetz eigenvalue.** The proof rewrites the eigen-equation as a Volterra equation from the axis,
`U(x) = U(0) + (1/μ) ∫₀ˣ w(s) log(s/x) U(s) ds`, which `U(0) · R_{1/μ}` also solves
(`graetz_mode_volterra`); the difference obeys `|E(x)| ≤ M (x/|μ|)ⁿ / n!` for every `n`. -/
theorem graetzOp_eigenvector_mode {f : HL} {μ : ℝ} (hμ : μ ≠ 0) (hf : graetzOp f = μ • f) :
    ∃ c : ℝ, f = c • graetzSymMode (1 / μ) ∧ c * graetzSeries (1 / μ) 1 = 0 := by
  sorry

/-- **Completeness of the Graetz modes.** The symmetrized regular modes `√w · R_q`, over all
Graetz eigenvalues `q` (`graetzSeries q 1 = 0`), have trivial orthogonal complement in
`L²(0,1)`. -/
theorem graetz_modes_complete :
    (Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
      graetzSymMode q.1))ᗮ = ⊥ := by
  sorry

/-- **Completeness, density form**: the span of the symmetrized modes is dense in `L²(0,1)`. -/
theorem graetz_modes_dense :
    (Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
      graetzSymMode q.1)).topologicalClosure = ⊤ := by
  sorry

end Coelestis.ChemicalEngineering
