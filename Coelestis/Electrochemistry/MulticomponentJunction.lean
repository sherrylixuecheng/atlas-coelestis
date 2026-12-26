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
Catalogue id: EC-14 (extension). Draft author: Claude Opus 5.6. Unbuilt.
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
  have hLocal : ∀ x ∈ uIcc x₁ x₂,
      dφ x = -q * ∑ i, κ i x / (∑ j, κ j x) * (du i x / z i) := by
    intro x hx
    have hS := (hκ x hx).ne'
    have h1 : (∑ i, κ i x) * dφ x + q * ∑ i, κ i x * (du i x / z i) = 0 := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← hCurrent x hx]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 : ∑ i, κ i x / (∑ j, κ j x) * (du i x / z i) =
        (∑ i, κ i x * (du i x / z i)) / ∑ j, κ j x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h2, ← mul_div_assoc, eq_div_iff hS]
    linarith
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ)
    (f' := fun x => -q * ∑ i, κ i x / (∑ j, κ j x) * (du i x / z i))
    (fun x hx => (hφ x hx).congr_deriv (hLocal x hx)) (hInt.const_mul (-q))
  rw [intervalIntegral.integral_const_mul] at h
  exact h.symm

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
  refine ⟨fun x => 2 - x, fun x => 20 / (5 - x) - 2 * (1 + x), fun _ => -1,
    fun x => 20 / (5 - x) ^ 2 - 2, fun x => -Real.log (4 + x),
    fun x => -(x / 4 - x ^ 2 / 40), fun x => -(1 / (4 + x)), fun x => -(1 / 4 - x / 20),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have h5 : 0 < 5 - x := by linarith
    have h4 : 0 < 4 + x := by linarith
    have h5' : 5 - x ≠ 0 := h5.ne'
    have h4' : 4 + x ≠ 0 := h4.ne'
    refine ⟨sub_pos.mpr (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : 2 * (1 + x) < 20 / (5 - x) := by
        rw [lt_div_iff₀ h5]
        nlinarith
      exact sub_pos.mpr h
    · exact ((hasDerivAt_id' x).const_sub 2)
    · have h1 : HasDerivAt (fun y : ℝ => 5 - y) (-1) x := (hasDerivAt_id' x).const_sub 5
      have h2 : HasDerivAt (fun y : ℝ => 20 / (5 - y)) (20 / (5 - x) ^ 2) x :=
        ((hasDerivAt_const x (20 : ℝ)).div h1 h5.ne').congr_deriv (by ring)
      have h3 : HasDerivAt (fun y : ℝ => 2 * (1 + y)) 2 x :=
        (((hasDerivAt_id' x).const_add 1).const_mul 2).congr_deriv (by ring)
      exact h2.sub h3
    · have h1 : HasDerivAt (fun y : ℝ => 4 + y) 1 x := (hasDerivAt_id' x).const_add 4
      exact (h1.log h4.ne').neg
    · have h1 : HasDerivAt (fun y : ℝ => y / 4 - y ^ 2 / 40) (1 / 4 - x / 20) x :=
        (((hasDerivAt_id' x).div_const 4).sub ((hasDerivAt_pow 2 x).div_const 40)).congr_deriv
          (by first | (norm_num; ring1) | norm_num | (push_cast; ring1))
      exact h1.neg
    · simp only [threeIonCurrent]
      field_simp
      ring
    · simp only [threeIonCurrent]
      field_simp
      ring
  · norm_num
  · norm_num
  · intro hEq
    have hLog : Real.log 5 - Real.log 4 = 9 / 40 := by
      norm_num at hEq
      linarith
    rw [← Real.log_div (by norm_num) (by norm_num)] at hLog
    have hExp : Real.exp (9 / 40) = 5 / 4 := by
      rw [← hLog, Real.exp_log (by norm_num)]
    have hQuad := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 40 by norm_num)
    rw [hExp] at hQuad
    norm_num at hQuad

end Coelestis.Electrochemistry
