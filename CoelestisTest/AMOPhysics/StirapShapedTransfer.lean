import Coelestis.AMOPhysics.StirapShapedTransfer

/-! AM-20 · A resonant pulse pair with a nonconstant envelope and regular ratio. -/
set_option autoImplicit false
namespace Coelestis.AMOPhysics

-- θ = π t²/2, Ω = t and r = π. Both pulses vanish at the initial endpoint.
example (t : ℝ) : HasDerivAt (fun s : ℝ => Real.pi * s ^ 2 / 2) (Real.pi * t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul Real.pi).div_const 2).congr_deriv
  ring

example : Real.pi * (0 : ℝ) ^ 2 / 2 = 0 ∧ Real.pi * (1 : ℝ) ^ 2 / 2 = Real.pi / 2 := by
  simp

-- Constant ratio K = 0 gives the explicit error guarantee at A = 100π.
example : 2 * (0 + |Real.pi|) / (100 * Real.pi) = 1 / 50 := by
  rw [abs_of_pos Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  <;> ring

-- AM-20.3: at the endpoint θ(1) = π/2 the bare target population in
-- `stirap_detuned_target_limit` is the dark-state population.
example (dR dI bR bI : ℝ) :
    (-Real.sin (Real.pi / 2) * dR + Real.cos (Real.pi / 2) * bR) ^ 2 +
      (-Real.sin (Real.pi / 2) * dI + Real.cos (Real.pi / 2) * bI) ^ 2 = dR ^ 2 + dI ^ 2 := by
  simp

end Coelestis.AMOPhysics
