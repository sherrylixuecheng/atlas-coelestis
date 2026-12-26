import CoelestisStatements.CondensedMatter.BCSFreeEnergyGap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Existence and uniqueness of the finite BCS gap (CD-06)

Theory: the finite mean-field gap equation `2/g = ∑ tanh(β E_i / 2) / E_i`, whose equivalence
with stationarity of the free energy is CD-40.
Setting: finitely many levels, none at the chemical potential for the threshold statement;
`g > 0`, `β > 0`.
Proved: the right side is strictly decreasing in the gap, so a positive gap is unique; it exists
exactly when `2/g` is below the zero-gap value; a one-level example with no positive gap.
Proof sketch: `tanh y / y` has derivative of the sign of `2 y - sinh (2 y)`.
Not covered: derivation of the mean-field free energy, Matsubara sums, the continuum limit.
Catalogue id: CD-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Set

/-- Right side of the finite gap equation. -/
noncomputable def bcsGapSum {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (β Δ : ℝ) : ℝ :=
  ∑ i, Real.sinh (β * bcsLevelEnergy (ξ i) Δ / 2) /
    (Real.cosh (β * bcsLevelEnergy (ξ i) Δ / 2) * bcsLevelEnergy (ξ i) Δ)

/-- The gap sum strictly decreases when the gap grows, as long as no level energy vanishes. -/
theorem bcsGapSum_lt {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ) {β Δ₁ Δ₂ : ℝ}
    (hβ : 0 < β) (hLevel : ∀ i, 0 < ξ i ^ 2 + Δ₁ ^ 2) (hΔ₁ : 0 ≤ Δ₁) (hLt : Δ₁ < Δ₂) :
    bcsGapSum ξ β Δ₂ < bcsGapSum ξ β Δ₁ := by
  sorry

/-- At most one positive gap solves the finite BCS equation. -/
theorem bcs_finite_gap_unique {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ)
    {g β Δ₁ Δ₂ : ℝ} (hβ : 0 < β) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hGap₁ : 2 / g = bcsGapSum ξ β Δ₁) (hGap₂ : 2 / g = bcsGapSum ξ β Δ₂) : Δ₁ = Δ₂ := by
  sorry

/-- With no level at the chemical potential, a positive gap exists exactly when the coupling
exceeds the finite threshold given by the zero-gap sum. -/
theorem bcs_finite_gap_exists_iff {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ)
    {g β : ℝ} (hg : 0 < g) (hβ : 0 < β) (hξ : ∀ i, ξ i ≠ 0) :
    (∃ Δ : ℝ, 0 < Δ ∧ 2 / g = bcsGapSum ξ β Δ) ↔ 2 / g < bcsGapSum ξ β 0 := by
  sorry

/-- Weak coupling at a finite temperature can allow no nonzero stationary gap: one level at
unit energy with `g = β = 1`. -/
theorem bcs_no_gap_counterexample :
    ∀ Δ : ℝ, Δ ≠ 0 → ¬ HasDerivAt (bcsFiniteFreeEnergy (fun _ : Fin 1 => (1 : ℝ)) 1 1) 0 Δ := by
  sorry

end Coelestis.CondensedMatter
