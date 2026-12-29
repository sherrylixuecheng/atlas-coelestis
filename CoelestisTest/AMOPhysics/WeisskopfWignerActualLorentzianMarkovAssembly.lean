import Coelestis.AMOPhysics.WeisskopfWignerActualLorentzianMarkovAssembly
import Mathlib.Tactic

/-! # AM-07 · A nontrivial time check of the actual Lorentzian amplitude -/

set_option autoImplicit false

open Complex Set

namespace Coelestis.AMOPhysics

/-- Loss rate one and width eight give initial kernel eight. At time
`log 2` the actual amplitude is real with value between 1/4 and 3/4,
as the Markov amplitude is 1/2 and the error is at most 1/4. -/
example :
    weisskopfWignerSpectralKernel (weisskopfWignerActualLorentzianSpectralMeasure 1 8) 0 = 8 ∧
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧
      (c (Real.log 2)).im = 0 ∧ (c (Real.log 2)).re ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have hK := (weisskopfWigner_actual_lorentzian_spectral_kernel 1 8 one_pos (by norm_num)).2 0 le_rfl
  norm_num at hK
  obtain ⟨c, hc, hc0, _, _, hReal, hBound⟩ :=
    weisskopfWigner_actual_lorentzian_markov_error 1 8 one_pos (by norm_num)
  have hTime : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hMarkov : Real.exp (-(1 : ℝ) * Real.log 2) = 1 / 2 := by
    rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    norm_num
  have hError : |(c (Real.log 2)).re - 1 / 2| ≤ 1 / 4 := by
    have h := hBound (Real.log 2) hTime
    rw [hReal (Real.log 2) hTime, hMarkov, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    norm_num at h
    exact h
  refine ⟨hK, c, hc, hc0, ?_, ?_⟩
  · exact (congrArg Complex.im (hReal (Real.log 2) hTime)).trans (Complex.ofReal_im _)
  · obtain ⟨hLower, hUpper⟩ := abs_le.mp hError
    exact ⟨by linarith, by linarith⟩

end Coelestis.AMOPhysics
