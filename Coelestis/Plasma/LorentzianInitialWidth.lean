import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Damping of the Lorentzian Volterra density depends on the initial width (PL-61)

Theory: PL-61 solves the density equation of a Lorentzian electron equilibrium when the initial
perturbation has the same velocity width as the equilibrium.
Setting: the same Volterra kernel with decay rate `2` and plasma frequency `1`, and initial free
streaming with decay rate `1` in place of `2`.
Proved: the explicit continuous solution of that equation, and that no constant multiple of
`exp (-2 t)` bounds it, so the PL-61 envelope needs the matching initial profile.
Proof sketch: explicit antiderivative of the memory integral.
Not covered: the kinetic equation behind the modified free-streaming term (paper proof only).
Catalogue id: PL-61. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open intervalIntegral

/-- Density for equilibrium rate `2`, initial rate `1`, unit frequency and unit amplitude. -/
noncomputable def mismatchedWidthDensity (t : ℝ) : ℝ :=
  Real.exp (-t) / 2 + Real.exp (-2 * t) * (Real.cos t + Real.sin t) / 2

/-- The density is continuous. -/
theorem mismatchedWidthDensity_continuous : Continuous mismatchedWidthDensity := by
  unfold mismatchedWidthDensity
  fun_prop

/-- Real memory integral of the density. -/
theorem mismatchedWidthDensity_memory (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (t - s) * Real.exp (-2 * (t - s)) * mismatchedWidthDensity s =
      Real.exp (-t) - mismatchedWidthDensity t := by
  let G : ℝ → ℝ := fun s => Real.exp (-2 * t) / 2 *
    ((t - s + 1) * Real.exp s + (t - s) * (Real.sin s - Real.cos s) - Real.cos s - Real.sin s)
  have hIntegrand (s : ℝ) : (t - s) * Real.exp (-2 * (t - s)) * mismatchedWidthDensity s =
      Real.exp (-2 * t) / 2 * ((t - s) * (Real.exp s + Real.cos s + Real.sin s)) := by
    have hOne : Real.exp (-2 * (t - s)) * Real.exp (-s) = Real.exp (-2 * t) * Real.exp s := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hTwo : Real.exp (-2 * (t - s)) * Real.exp (-2 * s) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    unfold mismatchedWidthDensity
    linear_combination (t - s) / 2 * hOne + (t - s) * (Real.cos s + Real.sin s) / 2 * hTwo
  have hDeriv (s : ℝ) : HasDerivAt G
      (Real.exp (-2 * t) / 2 * ((t - s) * (Real.exp s + Real.cos s + Real.sin s))) s := by
    have hLinear : HasDerivAt (fun s : ℝ => t - s) (-1) s := (hasDerivAt_id' s).const_sub t
    have hFirst := (hLinear.add_const 1).mul (Real.hasDerivAt_exp s)
    have hSecond := hLinear.mul ((Real.hasDerivAt_sin s).sub (Real.hasDerivAt_cos s))
    have hAll := (((hFirst.add hSecond).sub (Real.hasDerivAt_cos s)).sub
      (Real.hasDerivAt_sin s)).const_mul (Real.exp (-2 * t) / 2)
    refine hAll.congr_deriv ?_
    ring
  have hContinuous : Continuous fun s : ℝ =>
      Real.exp (-2 * t) / 2 * ((t - s) * (Real.exp s + Real.cos s + Real.sin s)) := by
    fun_prop
  rw [integral_congr (fun s _ => hIntegrand s),
    integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s) (hContinuous.intervalIntegrable 0 t)]
  have hHalf : Real.exp (-2 * t) * Real.exp t = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [G, mismatchedWidthDensity, Real.exp_zero, Real.cos_zero, Real.sin_zero]
  linear_combination hHalf / 2

/-- No multiple of the equilibrium envelope `exp (-2 t)` bounds the density. -/
theorem mismatchedWidthDensity_not_enveloped (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ M * Real.exp (-2 * t) < mismatchedWidthDensity t := by
  let t : ℝ := 2 * (|M| + 1)
  have ht : 0 ≤ t := by positivity
  refine ⟨t, ht, ?_⟩
  have hPos := Real.exp_pos (-2 * t)
  have hSplit : Real.exp (-t) = Real.exp (-2 * t) * Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hGrowth : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hBracket : M < (Real.exp t + (Real.cos t + Real.sin t)) / 2 := by
    have hM := le_abs_self M
    have hCos := Real.neg_one_le_cos t
    have hSin := Real.neg_one_le_sin t
    have htValue : t = 2 * (|M| + 1) := rfl
    linarith
  calc
    M * Real.exp (-2 * t) < (Real.exp t + (Real.cos t + Real.sin t)) / 2 * Real.exp (-2 * t) :=
      mul_lt_mul_of_pos_right hBracket hPos
    _ = mismatchedWidthDensity t := by
      unfold mismatchedWidthDensity
      rw [hSplit]
      ring

/-- The PL-61 conclusion fails when the free-streaming term decays at a different rate from the
memory kernel: the density solves the Volterra equation, starts at one, and has no envelope
with the rate of the kernel. -/
theorem lorentzian_mismatched_width_counterexample :
    ∃ ρ : ℝ → ℂ, Continuous ρ ∧ ρ 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → ρ t = ((Real.exp (-1 * t) : ℝ) : ℂ) * 1 +
        ∫ s in (0 : ℝ)..t, (-((1 : ℝ) : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          ((Real.exp (-2 * (t - s)) : ℝ) : ℂ) * ρ s) ∧
      ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖ρ t‖ ≤ M * Real.exp (-2 * t) := by
  refine ⟨fun t => ((mismatchedWidthDensity t : ℝ) : ℂ),
    Complex.continuous_ofReal.comp mismatchedWidthDensity_continuous, ?_, ?_, ?_⟩
  · norm_num [mismatchedWidthDensity]
  · intro t _
    have hCast : (∫ s in (0 : ℝ)..t, (-((1 : ℝ) : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
        ((Real.exp (-2 * (t - s)) : ℝ) : ℂ) * ((mismatchedWidthDensity s : ℝ) : ℂ)) =
        ((-(∫ s in (0 : ℝ)..t,
          (t - s) * Real.exp (-2 * (t - s)) * mismatchedWidthDensity s) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_ofReal]
      refine integral_congr fun s _ => ?_
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one]
      ring
    rw [hCast, mismatchedWidthDensity_memory, ← Complex.ofReal_one, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1
    rw [neg_one_mul]
    ring
  · rintro ⟨M, hM⟩
    obtain ⟨t, ht, hLarge⟩ := mismatchedWidthDensity_not_enveloped M
    have hBound := hM t ht
    rw [Complex.norm_real, Real.norm_eq_abs] at hBound
    linarith [le_abs_self (mismatchedWidthDensity t)]

end Coelestis.Plasma
