import Coelestis.Plasma.WoltjerGaugeInduction

set_option autoImplicit false

open Coelestis.Plasma

open scoped InnerProductSpace

example (t : ℝ) : ⟪(1 : ℝ), (2 : ℝ)⟫_ℝ = ⟪(1 : ℝ), (2 : ℝ)⟫_ℝ := by
  exact woltjer_gauge_induction_helicity (fun x : ℝ => 2 * x)
    (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa using hasDerivAt_const _ (1 : ℝ))
    (fun _ => by simpa using hasDerivAt_const _ (2 : ℝ))
    (fun _ => by norm_num)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) t
