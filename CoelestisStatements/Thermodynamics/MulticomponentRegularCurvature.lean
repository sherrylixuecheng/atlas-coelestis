import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Curvature of the regular solution with any number of components (TH-12)

Theory: on the composition simplex the mixing energy
`Σ x_i log x_i + (1/2) Σ_ij ω_ij x_i x_j` (units `kT = 1`, `ω` symmetric with zero diagonal)
has second derivative `Σ v_i² / x_i + Σ_ij ω_ij v_i v_j` along a direction `v` with zero sum.
Assumptions: finite component set, positive mole fractions summing to one, `Σ v_i = 0`.
Results: a lower bound from entrywise bounds `-m ≤ ω_ij ≤ M`; for nonnegative pair parameters,
nonnegative curvature on the whole open simplex exactly when every `ω_ij ≤ 2`.
Proof sketch: Cauchy–Schwarz gives `(Σ |v_i|)² ≤ Σ v_i² / x_i`, and `Σ v_i = 0` balances products
of equal and opposite sign. For necessity move two components against each other near their
equimolar binary edge.
Not covered: the passage from curvature to convexity of the free energy, and phase counts.
Catalogue id: TH-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

open scoped BigOperators

/-- Second directional derivative of the regular-solution mixing energy, `kT = 1`. -/
noncomputable def multiRegularCurvature {ι : Type*} [Fintype ι] (ω : ι → ι → ℝ)
    (x v : ι → ℝ) : ℝ :=
  ∑ i, v i ^ 2 / x i + ∑ i, ∑ j, ω i j * (v i * v j)

/-- Lower bound on the curvature from entrywise bounds on the interaction matrix. -/
theorem multiRegularCurvature_lower_bound {ι : Type*} [Fintype ι] {ω : ι → ι → ℝ}
    {M m : ℝ} (hUpper : ∀ i j, ω i j ≤ M) (hLower : ∀ i j, -m ≤ ω i j) {x v : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hxSum : ∑ i, x i = 1) (hvSum : ∑ i, v i = 0) :
    (1 - (M + m) / 2) * (∑ i, |v i|) ^ 2 ≤ multiRegularCurvature ω x v := by
  sorry

/-- A pair parameter above `2` gives negative curvature somewhere in the open simplex, for any
values of the other parameters. -/
theorem multiRegularCurvature_neg_of_large_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : ι → ι → ℝ} (hSymm : ∀ i j, ω i j = ω j i) (hDiag : ∀ i, ω i i = 0) {i j : ι}
    (hij : i ≠ j) (hLarge : 2 < ω i j) :
    ∃ x v : ι → ℝ, (∀ k, 0 < x k) ∧ ∑ k, x k = 1 ∧ ∑ k, v k = 0 ∧
      multiRegularCurvature ω x v < 0 := by
  sorry

/-- For nonnegative pair parameters the curvature is nonnegative on the whole open simplex iff
no pair parameter exceeds the binary critical value `2`. -/
theorem multiRegularCurvature_nonneg_iff {ι : Type*} [Fintype ι] {ω : ι → ι → ℝ}
    (hSymm : ∀ i j, ω i j = ω j i) (hDiag : ∀ i, ω i i = 0) (hNonneg : ∀ i j, 0 ≤ ω i j) :
    (∀ x v : ι → ℝ, (∀ k, 0 < x k) → ∑ k, x k = 1 → ∑ k, v k = 0 →
      0 ≤ multiRegularCurvature ω x v) ↔ ∀ i j, ω i j ≤ 2 := by
  sorry

end Coelestis.Thermodynamics
