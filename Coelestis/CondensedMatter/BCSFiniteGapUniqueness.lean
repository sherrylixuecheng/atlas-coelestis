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
Catalogue id: CD-06. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Set

/-- Right side of the finite gap equation. -/
noncomputable def bcsGapSum {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (β Δ : ℝ) : ℝ :=
  ∑ i, Real.sinh (β * bcsLevelEnergy (ξ i) Δ / 2) /
    (Real.cosh (β * bcsLevelEnergy (ξ i) Δ / 2) * bcsLevelEnergy (ξ i) Δ)

private theorem bcs_response_strictAnti {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (fun E => Real.sinh (β * E / 2) / (Real.cosh (β * E / 2) * E)) (Ioi 0) := by
  let R (E : ℝ) := Real.sinh (β * E / 2) / (Real.cosh (β * E / 2) * E)
  let a (E : ℝ) := β * E / 2
  let dR (E : ℝ) :=
    (a E - Real.sinh (a E) * Real.cosh (a E)) / (Real.cosh (a E) * E) ^ 2
  have hDeriv (E : ℝ) (hE : E ∈ Ioi (0 : ℝ)) : HasDerivAt R (dR E) E := by
    have hA : HasDerivAt a (β / 2) E := by
      simpa [a] using ((hasDerivAt_id' E).const_mul β).div_const 2
    have hDiv := hA.sinh.div (hA.cosh.mul (hasDerivAt_id' E)) (mul_pos (Real.cosh_pos _) hE).ne'
    convert hDiv using 1
    simp only [Pi.mul_apply]
    dsimp [dR, a]
    rw [div_left_inj' (pow_pos (mul_pos (Real.cosh_pos _) hE) _).ne']
    linear_combination -(β * E / 2) * Real.cosh_sq_sub_sinh_sq (β * E / 2)
  have hNeg (E : ℝ) (hE : E ∈ Ioi (0 : ℝ)) : dR E < 0 := by
    have hA : 0 < a E := by dsimp [a]; exact div_pos (mul_pos hβ hE) (by norm_num)
    have hSinh : a E < Real.sinh (a E) := Real.self_lt_sinh_iff.mpr hA
    have hHyperbolic : Real.sinh (a E) ≤ Real.sinh (a E) * Real.cosh (a E) :=
      le_mul_of_one_le_right (hA.trans hSinh).le (Real.one_le_cosh _)
    exact div_neg_of_neg_of_pos (sub_neg.mpr (hSinh.trans_le hHyperbolic))
      (pow_pos (mul_pos (Real.cosh_pos _) hE) _)
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun E hE => (hDeriv E hE).continuousAt.continuousWithinAt
  · intro E hE
    have hM := interior_subset hE
    rw [(hDeriv E hM).deriv]
    exact hNeg E hM

private theorem bcs_response_le {β E : ℝ} (hE : 0 < E) :
    Real.sinh (β * E / 2) / (Real.cosh (β * E / 2) * E) ≤ 1 / E := by
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_one (Real.cosh_pos _)).mpr (Real.sinh_lt_cosh _).le) hE.le

/-- The gap sum strictly decreases when the gap grows, as long as no level energy vanishes. -/
theorem bcsGapSum_lt {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ) {β Δ₁ Δ₂ : ℝ}
    (hβ : 0 < β) (hLevel : ∀ i, 0 < ξ i ^ 2 + Δ₁ ^ 2) (hΔ₁ : 0 ≤ Δ₁) (hLt : Δ₁ < Δ₂) :
    bcsGapSum ξ β Δ₂ < bcsGapSum ξ β Δ₁ := by
  unfold bcsGapSum
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have hSquare : ξ i ^ 2 + Δ₁ ^ 2 < ξ i ^ 2 + Δ₂ ^ 2 := by
    have hpos := mul_pos (sub_pos.mpr hLt) (add_pos_of_nonneg_of_pos hΔ₁ (hΔ₁.trans_lt hLt))
    nlinarith
  exact bcs_response_strictAnti hβ (Real.sqrt_pos.mpr (hLevel i))
    (Real.sqrt_pos.mpr ((hLevel i).trans hSquare)) (Real.sqrt_lt_sqrt (hLevel i).le hSquare)

/-- At most one positive gap solves the finite BCS equation. -/
theorem bcs_finite_gap_unique {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ)
    {g β Δ₁ Δ₂ : ℝ} (hβ : 0 < β) (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hGap₁ : 2 / g = bcsGapSum ξ β Δ₁) (hGap₂ : 2 / g = bcsGapSum ξ β Δ₂) : Δ₁ = Δ₂ := by
  rcases lt_trichotomy Δ₁ Δ₂ with hLt | hEq | hLt
  · have h := bcsGapSum_lt ξ hβ (fun i => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hΔ₁)) hΔ₁.le hLt
    rw [← hGap₂, ← hGap₁] at h
    exact (lt_irrefl _ h).elim
  · exact hEq
  · have h := bcsGapSum_lt ξ hβ (fun i => add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hΔ₂)) hΔ₂.le hLt
    rw [← hGap₂, ← hGap₁] at h
    exact (lt_irrefl _ h).elim

/-- With no level at the chemical potential, a positive gap exists exactly when the coupling
exceeds the finite threshold given by the zero-gap sum. -/
theorem bcs_finite_gap_exists_iff {ι : Type*} [Fintype ι] [Nonempty ι] (ξ : ι → ℝ)
    {g β : ℝ} (hg : 0 < g) (hβ : 0 < β) (hξ : ∀ i, ξ i ≠ 0) :
    (∃ Δ : ℝ, 0 < Δ ∧ 2 / g = bcsGapSum ξ β Δ) ↔ 2 / g < bcsGapSum ξ β 0 := by
  have hLevel (i : ι) : 0 < ξ i ^ 2 + (0 : ℝ) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hξ i)) (sq_nonneg _)
  constructor
  · rintro ⟨Δ, hΔ, hEq⟩
    rw [hEq]
    exact bcsGapSum_lt ξ hβ hLevel le_rfl hΔ
  · intro hAtZero
    let B : ℝ := 1 + (Fintype.card ι : ℝ) * g
    have hB : 0 < B := by dsimp [B]; positivity
    have hSumContinuous : Continuous (fun Δ => bcsGapSum ξ β Δ) := by
      unfold bcsGapSum
      apply continuous_finsetSum
      intro i _
      have hE : Continuous (bcsLevelEnergy (ξ i)) := by unfold bcsLevelEnergy; fun_prop
      have hArg := (hE.const_mul β).div_const 2
      exact (Real.continuous_sinh.comp hArg).div
        ((Real.continuous_cosh.comp hArg).mul hE)
        (fun Δ => mul_ne_zero (Real.cosh_pos _).ne' (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hξ i)) (sq_nonneg Δ))).ne')
    have hGapUpper : bcsGapSum ξ β B ≤ (Fintype.card ι : ℝ) / B := by
      calc
        _ ≤ ∑ _ : ι, (1 / B : ℝ) := by
          unfold bcsGapSum
          apply Finset.sum_le_sum
          intro i _
          have hE : B ≤ bcsLevelEnergy (ξ i) B := by
            calc
              B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB.le).symm
              _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg (ξ i)))
          have hEPos := hB.trans_le hE
          exact (bcs_response_le (β := β) hEPos).trans
            (one_div_le_one_div_of_le hB hE)
        _ = _ := by simp [div_eq_mul_inv, nsmul_eq_mul]
    have hUpper : bcsGapSum ξ β B < 2 / g := by
      refine hGapUpper.trans_lt ?_
      apply (div_lt_div_iff₀ hB hg).mpr
      dsimp [B]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ Fintype.card ι by positivity) hg.le]
    obtain ⟨Δ, hΔ, hEq⟩ := intermediate_value_Icc' hB.le hSumContinuous.continuousOn
      ⟨hUpper.le, hAtZero.le⟩
    have hΔPos : 0 < Δ := lt_of_le_of_ne hΔ.1 (by rintro rfl; exact hAtZero.ne hEq.symm)
    exact ⟨Δ, hΔPos, hEq.symm⟩

/-- Weak coupling at a finite temperature can allow no nonzero stationary gap: one level at
unit energy with `g = β = 1`. -/
theorem bcs_no_gap_counterexample :
    ∀ Δ : ℝ, Δ ≠ 0 → ¬ HasDerivAt (bcsFiniteFreeEnergy (fun _ : Fin 1 => (1 : ℝ)) 1 1) 0 Δ := by
  intro Δ hΔ hStationary
  have hEq := (bcs_finite_gap_iff_stationary (fun _ : Fin 1 => (1 : ℝ))
    (g := 1) (β := 1) (by norm_num) (by norm_num) hΔ).mp hStationary
  have hE : 1 ≤ bcsLevelEnergy 1 Δ := by
    unfold bcsLevelEnergy
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 ^ 2 + Δ ^ 2 by nlinarith [sq_nonneg Δ])
  have hEPos : 0 < bcsLevelEnergy 1 Δ := zero_lt_one.trans_le hE
  have hBound := (bcs_response_le (β := 1) hEPos).trans (one_div_le_one_div_of_le zero_lt_one hE)
  simp only [Fin.sum_univ_one, div_one] at hEq
  rw [← hEq] at hBound
  norm_num at hBound

end Coelestis.CondensedMatter
