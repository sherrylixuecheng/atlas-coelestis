import Coelestis.AMOPhysics.WeisskopfWignerLorentzianBath

/-!
# AM-07 · A resonant continuum with a nonconstant causal amplitude

The critically damped trajectory at decay rate 2 and spectral width 8
gives a Volterra witness with an explicitly nonzero memory correction.
-/

set_option autoImplicit false

open Set

namespace Coelestis.AMOPhysics

private noncomputable def bathAmplitude (t : ℝ) : ℝ := (1 + 4 * t) * Real.exp (-4 * t)
private noncomputable def bathLag (t : ℝ) : ℝ := 8 * t * Real.exp (-4 * t)

private theorem bathExp_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-4 * s)) (-4 * Real.exp (-4 * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-4 : ℝ)).exp

private theorem bathAmplitude_deriv (t : ℝ) :
    HasDerivAt bathAmplitude (-(2 : ℝ) * bathLag t) t := by
  apply ((((hasDerivAt_id' t).const_mul (4 : ℝ)).const_add 1).mul
    (bathExp_deriv t)).congr_deriv
  norm_num [bathLag] <;> ring

private theorem bathLag_deriv (t : ℝ) :
    HasDerivAt bathLag (8 * (bathAmplitude t - bathLag t)) t := by
  apply (((hasDerivAt_id' t).const_mul (8 : ℝ)).mul (bathExp_deriv t)).congr_deriv
  norm_num [bathAmplitude, bathLag] <;> ring

example : weisskopfWignerLorentzianBathKernel 2 1 = 2 * Real.exp (-2) := by
  simpa using weisskopfWigner_lorentzian_bath_kernel 2 1 (by norm_num) (by norm_num)

example : |5 * Real.exp (-4) - Real.exp (-2)| ≤ 1 / 2 := by
  have hCont : Continuous bathAmplitude :=
    continuous_iff_continuousAt.mpr fun u => (bathAmplitude_deriv u).continuousAt
  have hEvo (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : HasDerivAt bathAmplitude
      (-(2 : ℝ) * ∫ s in (0 : ℝ)..u,
        weisskopfWignerLorentzianBathKernel 8 (u - s) * bathAmplitude s) u := by
    have hLag := weisskopfWigner_exponential_memory_lag 8 1 bathAmplitude bathLag
      hCont.continuousOn (fun v _ => bathLag_deriv v) (by simp [bathLag]) u hu
    rw [show (∫ s in (0 : ℝ)..u, weisskopfWignerLorentzianBathKernel 8 (u - s) * bathAmplitude s) =
        ∫ s in (0 : ℝ)..u, 8 * Real.exp (-8 * (u - s)) * bathAmplitude s by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hu.1] at hs
      change weisskopfWignerLorentzianBathKernel 8 (u - s) * bathAmplitude s =
        8 * Real.exp (-8 * (u - s)) * bathAmplitude s
      rw [weisskopfWigner_lorentzian_bath_kernel 8 (u - s) (by norm_num) (sub_nonneg.mpr hs.2)],
      ← hLag]
    exact bathAmplitude_deriv u
  have h := weisskopfWigner_lorentzian_bath_markov_error 2 8 1 bathAmplitude
    (by norm_num) (by norm_num) hCont (by simp [bathAmplitude]) hEvo 1 (by norm_num [mem_Icc])
  norm_num [bathAmplitude] at h ⊢
  exact h

end Coelestis.AMOPhysics
