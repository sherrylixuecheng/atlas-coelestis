import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# EC-14 · Cell with a multicomponent liquid junction

**Theory.** Along the junction coordinate `x`, ion `i` has valence `z i`, partial conductivity
`κ i x` and log activity `u i x`; `q = RT/F`. The current carried by ion `i` is proportional to
`κᵢ (φ' + (q/zᵢ) uᵢ')`. No relation between the activity gradients of different ions is assumed.

**Results.** Zero total current gives `φ' = -q Σ (tᵢ/zᵢ) uᵢ'` with `tᵢ = κᵢ/Σκ`, and integration
gives the junction voltage (`junction_voltage_of_zero_current`). For electrodes reversible to
ion `j` the terminal voltage adds `(q/zⱼ) Δuⱼ` (`cell_emf_of_zero_current`). With two or more
independent activities the value depends on the composition profile, not only on its end points
(`junction_profile_dependence`), so no formula in the end activities alone can hold in general.

**Proof sketch.** Solve the linear current balance and use the fundamental theorem of calculus.
For the example take ideal ions H⁺, K⁺, Cl⁻ with mobilities `3 : 1 : 1`, `q = 1`; the balance is
`φ' = -h'/(2h + k)`. Two profiles from `(h, k) = (1, 2)` to `(2, 1)` give `log (5/4)` and `9/40`.

**Not covered.** A transport model that selects the profile. A species with `z i = 0` contributes
zero here through the convention `x / 0 = 0`.
Catalogue id: EC-14 (extension). Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Set MeasureTheory

/-- Junction voltage of an arbitrary electrolyte from zero total current. -/
theorem junction_voltage_of_zero_current {ι : Type*} [Fintype ι] (q x₁ x₂ : ℝ) (z : ι → ℝ)
    (κ du : ι → ℝ → ℝ) (φ dφ : ℝ → ℝ)
    (hκ : ∀ x ∈ uIcc x₁ x₂, 0 < ∑ i, κ i x)
    (hφ : ∀ x ∈ uIcc x₁ x₂, HasDerivAt φ (dφ x) x)
    (hCurrent : ∀ x ∈ uIcc x₁ x₂, ∑ i, κ i x * (dφ x + q / z i * du i x) = 0)
    (hInt : IntervalIntegrable (fun x => ∑ i, κ i x / (∑ j, κ j x) * (du i x / z i))
      volume x₁ x₂) :
    φ x₂ - φ x₁ = -q * ∫ x in x₁..x₂, ∑ i, κ i x / (∑ j, κ j x) * (du i x / z i) := by
  let f (x : ℝ) := ∑ i, κ i x / (∑ j, κ j x) * (du i x / z i)
  have hGrad (x : ℝ) (hx : x ∈ uIcc x₁ x₂) : dφ x = -q * f x := by
    have hBalance := hCurrent x hx
    have hPos := hκ x hx
    let total := ∑ j, κ j x
    apply mul_right_cancel₀ (show total ≠ 0 from hPos.ne')
    have hTerm (i : ι) :
        -q * (κ i x / total * (du i x / z i) * total) =
          -(κ i x * (q / z i * du i x)) := by
      calc
        _ = -(q * κ i x * (du i x / z i) * (total⁻¹ * total)) := by
          simp only [div_eq_mul_inv]
          ring
        _ = _ := by
          rw [inv_mul_cancel₀ (show total ≠ 0 from hPos.ne'), mul_one]
          simp only [div_eq_mul_inv]
          ring
    simp_rw [mul_add] at hBalance
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hBalance
    change dφ x * total = -q * (∑ i, κ i x / total * (du i x / z i)) * total
    have hSum : -q * (∑ i, κ i x / total * (du i x / z i)) * total =
        -(∑ i, κ i x * (q / z i * du i x)) := by
      rw [mul_assoc (-q), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => hTerm i)
    rw [hSum]
    linarith only [hBalance, show total * dφ x = dφ x * total from mul_comm _ _]
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => (hφ x hx).congr_deriv (hGrad x hx)) (hInt.const_mul _)).symm

/-- Terminal voltage with electrodes reversible to ion `j`. -/
theorem cell_emf_of_zero_current {ι : Type*} [Fintype ι] (q x₁ x₂ : ℝ) (z : ι → ℝ)
    (κ u du : ι → ℝ → ℝ) (φ dφ : ℝ → ℝ) (j : ι)
    (hκ : ∀ x ∈ uIcc x₁ x₂, 0 < ∑ i, κ i x)
    (hφ : ∀ x ∈ uIcc x₁ x₂, HasDerivAt φ (dφ x) x)
    (hu : ∀ x ∈ uIcc x₁ x₂, HasDerivAt (u j) (du j x) x)
    (hCurrent : ∀ x ∈ uIcc x₁ x₂, ∑ i, κ i x * (dφ x + q / z i * du i x) = 0)
    (hInt : IntervalIntegrable (fun x => ∑ i, κ i x / (∑ k, κ k x) * (du i x / z i))
      volume x₁ x₂)
    (hIntU : IntervalIntegrable (du j) volume x₁ x₂) :
    (φ x₂ - φ x₁) + q / z j * (u j x₂ - u j x₁) =
      q * ((∫ x in x₁..x₂, du j x) / z j -
        ∫ x in x₁..x₂, ∑ i, κ i x / (∑ k, κ k x) * (du i x / z i)) := by
  rw [junction_voltage_of_zero_current q x₁ x₂ z κ du φ dφ hκ hφ hCurrent hInt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hu hIntU]
  ring

/-- Total current for ideal H⁺, K⁺, Cl⁻ with mobilities `3 : 1 : 1`, concentrations
`h, k, h + k`, gradients `dh, dk, dh + dk`, field `dφ` and `RT/F = 1`. -/
def threeIonCurrent (h k dh dk dφ : ℝ) : ℝ :=
  3 * (h * dφ + dh) + (k * dφ + dk) + ((h + k) * dφ - (dh + dk))

/-- Two zero-current junctions with the same terminal compositions and different voltages. -/
theorem junction_profile_dependence :
    ∃ (kA kB dkA dkB φA φB dφA dφB : ℝ → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < kA x ∧ 0 < kB x ∧
        HasDerivAt kA (dkA x) x ∧ HasDerivAt kB (dkB x) x ∧
        HasDerivAt φA (dφA x) x ∧ HasDerivAt φB (dφB x) x ∧
        threeIonCurrent (1 + x) (kA x) 1 (dkA x) (dφA x) = 0 ∧
        threeIonCurrent (1 + x) (kB x) 1 (dkB x) (dφB x) = 0) ∧
      kA 0 = kB 0 ∧ kA 1 = kB 1 ∧ φA 1 - φA 0 ≠ φB 1 - φB 0 := by
  let kA (x : ℝ) := 2 - x
  let kB (x : ℝ) := 20 / (5 - x) - 2 * (1 + x)
  let φA (x : ℝ) := -Real.log (4 + x)
  let φB (x : ℝ) := -(x / 4 - x ^ 2 / 40)
  let dA (x : ℝ) := -(4 + x)⁻¹
  let dB (x : ℝ) := -(5 - x) / 20
  let dkB (x : ℝ) := 20 / (5 - x) ^ 2 - 2
  have hA (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt φA (dA x) x := by
    have hLin := (hasDerivAt_id' x).const_add 4
    have h := (hLin.log (by linarith [hx.1] : 4 + x ≠ 0)).neg
    convert h using 1 <;> first | rfl | simp [one_div, dA, add_comm]
  have hB (x : ℝ) : HasDerivAt φB (dB x) x := by
    convert (((hasDerivAt_id' x).div_const 4).sub ((hasDerivAt_pow 2 x).div_const 40)).neg using 1
    dsimp [dB]
    ring
  refine ⟨kA, kB, fun _ => -1, dkB, φA, φB, dA, dB, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hDen : 0 < 5 - x := by linarith [hx.2]
    refine ⟨by dsimp [kA]; linarith [hx.2], ?_, ?_, ?_, hA x hx, hB x, ?_, ?_⟩
    · dsimp [kB]
      apply sub_pos.mpr
      exact (lt_div_iff₀ hDen).mpr (by nlinarith [hx.1, hx.2, sq_nonneg x])
    · convert (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x) using 1 <;> norm_num
    · have hInv := ((hasDerivAt_const x (20 : ℝ)).div
        ((hasDerivAt_const x (5 : ℝ)).sub (hasDerivAt_id' x)) hDen.ne')
      have hLin := ((hasDerivAt_id' x).const_add 1).const_mul 2
      convert hInv.sub hLin using 1
      dsimp [dkB]
      ring
    · unfold threeIonCurrent
      dsimp [kA, dA]
      field_simp [show 4 + x ≠ 0 by linarith [hx.1]]
      ring
    · unfold threeIonCurrent
      dsimp [kB, dB]
      field_simp [hDen.ne']
      ring
  · norm_num [kA, kB]
  · norm_num [kA, kB]
  · let Δ (x : ℝ) := φA x - φB x
    have hIncreasing : StrictMonoOn Δ (Icc (0 : ℝ) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun x hx => ((hA x hx).sub (hB x)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        change 0 < deriv (φA - φB) x
        rw [((hA x ⟨hx.1.le, hx.2.le⟩).sub (hB x)).deriv]
        have hDiff : dA x - dB x = x * (1 - x) / (20 * (4 + x)) := by
          dsimp [dA, dB]
          field_simp [show 4 + x ≠ 0 by linarith [hx.1]]
          ring
        rw [hDiff]
        exact div_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (by nlinarith [hx.1])
    have h := hIncreasing (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) zero_lt_one
    dsimp [Δ] at h
    intro heq
    linarith

end Coelestis.Electrochemistry
