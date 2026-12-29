import CoelestisShared.Graetz.Completeness
import Coelestis.ChemicalEngineering.GraetzGreenOperator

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

/-! ### Injectivity of the Green operator -/

/-! ### The Volterra form from the axis -/

/-! ### Eigenvectors are regular modes (axis uniqueness) -/

/-- **Completeness, density form**: the span of the symmetrized modes is dense in `L²(0,1)`. -/
theorem graetz_modes_dense :
    (Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
      graetzSymMode q.1)).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr graetz_modes_complete

end Coelestis.ChemicalEngineering
