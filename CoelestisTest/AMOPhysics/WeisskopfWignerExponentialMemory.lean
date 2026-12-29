import Coelestis.AMOPhysics.WeisskopfWignerExponentialMemory

/-!
# AM-07 · Critically damped exponential-memory example

For γ = 1 and λ = 4, the nonconstant amplitude `(1+2t)e^(−2t)`
and lag `4t e^(−2t)` satisfy the auxiliary equations exactly.
-/

set_option autoImplicit false

open Set

namespace Coelestis.AMOPhysics

private noncomputable def sampleAmplitude (t : ℝ) : ℝ := (1 + 2 * t) * Real.exp (-2 * t)
private noncomputable def sampleLag (t : ℝ) : ℝ := 4 * t * Real.exp (-2 * t)

private theorem sampleExp_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp

private theorem sampleAmplitude_deriv (t : ℝ) :
    HasDerivAt sampleAmplitude (-(1 : ℝ) * sampleLag t) t := by
  apply ((((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add 1).mul
    (sampleExp_deriv t)).congr_deriv
  norm_num [sampleLag] <;> ring

private theorem sampleLag_deriv (t : ℝ) :
    HasDerivAt sampleLag (4 * (sampleAmplitude t - sampleLag t)) t := by
  apply (((hasDerivAt_id' t).const_mul (4 : ℝ)).mul (sampleExp_deriv t)).congr_deriv
  norm_num [sampleAmplitude, sampleLag] <;> ring

example : |3 * Real.exp (-2) - Real.exp (-1)| ≤ 1 / 2 := by
  have h := weisskopfWigner_exponential_memory_markov_error 1 4 1 sampleAmplitude sampleLag
    (by norm_num) (by norm_num) (fun s _ => sampleAmplitude_deriv s)
    (fun s _ => sampleLag_deriv s) (by simp [sampleAmplitude]) (by simp [sampleLag])
    1 (by norm_num [mem_Icc])
  norm_num [sampleAmplitude] at h
  exact h

example :
    (∫ s in (0 : ℝ)..1, 4 * Real.exp (-4 * (1 - s)) * sampleAmplitude s) =
      4 * Real.exp (-2) := by
  have hc : Continuous sampleAmplitude :=
    continuous_iff_continuousAt.mpr fun s => (sampleAmplitude_deriv s).continuousAt
  rw [← weisskopfWigner_exponential_memory_lag 4 1 sampleAmplitude sampleLag hc.continuousOn
    (fun s _ => sampleLag_deriv s) (by simp [sampleLag]) 1 (by norm_num [mem_Icc])]
  norm_num [sampleLag]

end Coelestis.AMOPhysics
