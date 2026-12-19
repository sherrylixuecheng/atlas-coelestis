import Coelestis.Plasma.LorentzianVolterraResponse

set_option autoImplicit false

namespace Coelestis.Plasma

open scoped Interval

/-- The positively damped unit mode satisfies the full nonzero memory equation. -/
example (t : ℝ) : |Real.exp (-t) * Real.cos t| ≤ Real.exp (-t) := by
  let E : ℝ → ℝ := fun t => Real.exp (-t) * Real.cos t
  have hE : Continuous E := by unfold E; fun_prop
  have hcancel (s : ℝ) : Real.exp (1 * s) * E s = Real.cos s := by
    simp [E, ← mul_assoc, ← Real.exp_add]
  have hfirst (s : ℝ) : (∫ r in 0..s, Real.cos r) = Real.sin s := by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => Real.hasDerivAt_sin r) (Real.continuous_cos.intervalIntegrable 0 s))
  have hsecond (s : ℝ) : (∫ r in 0..s, Real.sin r) = 1 - Real.cos s := by
    have hd (r : ℝ) : HasDerivAt (fun x => -Real.cos x) (Real.sin r) r := by
      simpa only [neg_neg] using (Real.hasDerivAt_cos r).fun_neg
    simpa [sub_eq_add_neg, add_comm] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => hd r) (Real.continuous_sin.intervalIntegrable 0 s))
  have hEq (s : ℝ) : Real.exp (1 * s) * E s =
      1 - (1 : ℝ) ^ 2 * (∫ x in 0..s, ∫ r in 0..x, Real.exp (1 * r) * E r) := by
    simp_rw [hcancel, hfirst, hsecond]
    ring
  simpa [E] using abs_lorentzian_volterra_response_le E 1 1 1 hE hEq t

end Coelestis.Plasma
