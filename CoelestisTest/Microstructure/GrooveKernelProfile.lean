import Coelestis.Microstructure.GrooveKernelProfile

set_option autoImplicit false
open Coelestis.Microstructure Filter
open scoped Topology

example (K : ℝ → ℝ) (x : ℝ) : grooveProfile K 0 x = 0 := by
  simp [grooveProfile]

example (s x : ℝ) : grooveProfile (fun _ => 0) s x = 0 := by
  simp [grooveProfile, grooveTail]

/-- Non-vacuity of the decay theorem with the Gaussian kernel `exp(-y²)`, which is
integrable together with its first moment: the profile vanishes at infinity. -/
example (s : ℝ) :
    Tendsto (grooveProfile (fun y => Real.exp (-1 * y ^ 2)) s) atTop (𝓝 0) :=
  groove_profile_decay (integrable_exp_neg_mul_sq one_pos)
    (integrable_mul_exp_neg_mul_sq one_pos) s

/-- The slope formula for the same continuous Gaussian kernel. -/
example (s x : ℝ) :
    HasDerivAt (grooveProfile (fun y => Real.exp (-1 * y ^ 2)) s)
      (2 * s * grooveTail (fun y => Real.exp (-1 * y ^ 2)) x) x :=
  groove_profile_deriv (by fun_prop) (integrable_exp_neg_mul_sq one_pos)
    (integrable_mul_exp_neg_mul_sq one_pos) s x
