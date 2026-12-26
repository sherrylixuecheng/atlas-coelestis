import Coelestis.CondensedMatter.BCSFreeEnergyGap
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

private lemma tanh_div_strictAnti :
    StrictAntiOn (fun y : ℝ => Real.sinh y / (Real.cosh y * y)) (Ioi 0) := by
  have hDeriv (y : ℝ) (hy : 0 < y) :
      HasDerivAt (fun y : ℝ => Real.sinh y / (Real.cosh y * y))
        ((Real.cosh y * (Real.cosh y * y) - Real.sinh y * (Real.sinh y * y + Real.cosh y * 1)) /
          (Real.cosh y * y) ^ 2) y :=
    (Real.hasDerivAt_sinh y).div ((Real.hasDerivAt_cosh y).mul (hasDerivAt_id' y))
      (mul_pos (Real.cosh_pos y) hy).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun y hy => (hDeriv y hy).continuousAt.continuousWithinAt) fun y hy => ?_
  rw [interior_Ioi] at hy
  have hy' : 0 < y := hy
  rw [(hDeriv y hy').deriv]
  refine div_neg_of_neg_of_pos ?_ (pow_pos (mul_pos (Real.cosh_pos y) hy') 2)
  have hDouble : 2 * y < Real.sinh (2 * y) := Real.self_lt_sinh_iff.mpr (by linarith)
  rw [Real.sinh_two_mul] at hDouble
  have hSquare := Real.cosh_sq y
  nlinarith

private lemma level_term_lt {β E₁ E₂ : ℝ} (hβ : 0 < β) (hE : 0 < E₁) (hLt : E₁ < E₂) :
    Real.sinh (β * E₂ / 2) / (Real.cosh (β * E₂ / 2) * E₂) <
      Real.sinh (β * E₁ / 2) / (Real.cosh (β * E₁ / 2) * E₁) := by
  have hScale (E : ℝ) (hPos : 0 < E) : Real.sinh (β * E / 2) / (Real.cosh (β * E / 2) * E) =
      β / 2 * (Real.sinh (β * E / 2) / (Real.cosh (β * E / 2) * (β * E / 2))) := by
    have hCosh := (Real.cosh_pos (β * E / 2)).ne'
    field_simp
  rw [hScale E₁ hE, hScale E₂ (hE.trans hLt)]
  refine mul_lt_mul_of_pos_left (tanh_div_strictAnti ?_ ?_ ?_) (by linarith)
  · exact mem_Ioi.mpr (by positivity)
  · exact mem_Ioi.mpr (by have := hE.trans hLt; positivity)
  · have := mul_lt_mul_of_pos_left hLt hβ
    linarith

/-- The gap sum strictly decreases when the gap grows, as long as no level energy vanishes. -/
theorem bcsGapSum_lt {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ) {β Δ₁ Δ₂ : ℝ}
    (hβ : 0 < β) (hLevel : ∀ i, 0 < ξ i ^ 2 + Δ₁ ^ 2) (hΔ₁ : 0 ≤ Δ₁) (hLt : Δ₁ < Δ₂) :
    bcsGapSum ξ β Δ₂ < bcsGapSum ξ β Δ₁ := by
  have hSquares : Δ₁ ^ 2 < Δ₂ ^ 2 := by nlinarith
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  refine level_term_lt hβ (Real.sqrt_pos.mpr (hLevel i)) ?_
  exact Real.sqrt_lt_sqrt (hLevel i).le (by linarith)

/-- At most one positive gap solves the finite BCS equation. -/
theorem bcs_finite_gap_unique {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ)
    {g β Δ₁ Δ₂ : ℝ} (hβ : 0 < β) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hGap₁ : 2 / g = bcsGapSum ξ β Δ₁) (hGap₂ : 2 / g = bcsGapSum ξ β Δ₂) : Δ₁ = Δ₂ := by
  have hLevel (Δ : ℝ) (hΔ : 0 < Δ) (i : ι) : 0 < ξ i ^ 2 + Δ ^ 2 := by positivity
  rcases lt_trichotomy Δ₁ Δ₂ with h | h | h
  · have := bcsGapSum_lt ξ hβ (hLevel Δ₁ hΔ₁) hΔ₁.le h
    linarith
  · exact h
  · have := bcsGapSum_lt ξ hβ (hLevel Δ₂ hΔ₂) hΔ₂.le h
    linarith

/-- With no level at the chemical potential, a positive gap exists exactly when the coupling
exceeds the finite threshold given by the zero-gap sum. -/
theorem bcs_finite_gap_exists_iff {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ)
    {g β : ℝ} (hg : 0 < g) (hβ : 0 < β) (hξ : ∀ i, ξ i ≠ 0) :
    (∃ Δ : ℝ, 0 < Δ ∧ 2 / g = bcsGapSum ξ β Δ) ↔ 2 / g < bcsGapSum ξ β 0 := by
  have hLevel (Δ : ℝ) (i : ι) : 0 < ξ i ^ 2 + Δ ^ 2 := by
    have := sq_pos_of_ne_zero (hξ i)
    positivity
  constructor
  · rintro ⟨Δ, hΔ, hGap⟩
    rw [hGap]
    exact bcsGapSum_lt ξ hβ (hLevel 0) le_rfl hΔ
  · intro hThreshold
    have hCard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    let D : ℝ := Fintype.card ι * g
    have hD : 0 < D := mul_pos hCard hg
    have hTail : bcsGapSum ξ β D ≤ 2 / g := by
      have hTerm (i : ι) : Real.sinh (β * bcsLevelEnergy (ξ i) D / 2) /
          (Real.cosh (β * bcsLevelEnergy (ξ i) D / 2) * bcsLevelEnergy (ξ i) D) ≤ 1 / D := by
        have hE : D ≤ bcsLevelEnergy (ξ i) D :=
          Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ξ i)])
        have hCosh := Real.cosh_pos (β * bcsLevelEnergy (ξ i) D / 2)
        rw [← div_div]
        refine div_le_div₀ zero_le_one ?_ hD hE
        exact (div_le_one hCosh).mpr (Real.sinh_lt_cosh _).le
      calc
        bcsGapSum ξ β D ≤ ∑ _i : ι, 1 / D := Finset.sum_le_sum fun i _ => hTerm i
        _ = 1 / g := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [D]
          field_simp
        _ ≤ 2 / g := div_le_div_of_nonneg_right (by norm_num) hg.le
    have hContinuous : Continuous (bcsGapSum ξ β) := by
      unfold bcsGapSum bcsLevelEnergy
      refine continuous_finsetSum _ fun i _ => ?_
      refine Continuous.div (by fun_prop) (by fun_prop) fun Δ => ?_
      exact (mul_pos (Real.cosh_pos _) (Real.sqrt_pos.mpr (hLevel Δ i))).ne'
    obtain ⟨Δ, hΔ, hValue⟩ := intermediate_value_Icc' hD.le hContinuous.continuousOn
      (show 2 / g ∈ Icc (bcsGapSum ξ β D) (bcsGapSum ξ β 0) from ⟨hTail, hThreshold.le⟩)
    refine ⟨Δ, lt_of_le_of_ne hΔ.1 fun hZero => ?_, hValue.symm⟩
    rw [← hZero] at hValue
    exact hThreshold.ne hValue.symm

/-- Weak coupling at a finite temperature can allow no nonzero stationary gap: one level at
unit energy with `g = β = 1`. -/
theorem bcs_no_gap_counterexample :
    ∀ Δ : ℝ, Δ ≠ 0 → ¬ HasDerivAt (bcsFiniteFreeEnergy (fun _ : Fin 1 => (1 : ℝ)) 1 1) 0 Δ := by
  intro Δ hΔ hStationary
  have hGap := (bcs_finite_gap_iff_stationary (fun _ : Fin 1 => (1 : ℝ)) one_pos one_pos hΔ).mp
    hStationary
  rw [Fin.sum_univ_one] at hGap
  let E := bcsLevelEnergy 1 Δ
  have hE : 1 ≤ E := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg Δ])
  have hCosh := Real.cosh_pos (1 * E / 2)
  have hSmall : Real.sinh (1 * E / 2) / (Real.cosh (1 * E / 2) * E) ≤ 1 := by
    rw [div_le_one (mul_pos hCosh (by linarith))]
    calc
      Real.sinh (1 * E / 2) ≤ Real.cosh (1 * E / 2) := (Real.sinh_lt_cosh _).le
      _ ≤ Real.cosh (1 * E / 2) * E := le_mul_of_one_le_right hCosh.le hE
  have hTwo : (2 : ℝ) / 1 ≤ 1 := hGap.le.trans hSmall
  norm_num at hTwo

end Coelestis.CondensedMatter
