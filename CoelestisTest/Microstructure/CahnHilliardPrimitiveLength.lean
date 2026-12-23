import Coelestis.Microstructure.CahnHilliardPrimitiveLength

/-! MK-15 · Zero concentration has zero primitive length. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example (D t : ℝ) : chPrimitiveLength D (fun _ _ => 0) t = 0 := by
  simp [chPrimitiveLength, chCenteredPrimitive, chPrimitive]

/-! Non-degenerate instance on the period `D = 2π`: the growing field `c(t, x) = t cos x`
with `∂ₜc = cos x` is driven by the flux `j(t, x) = sin x`, whose cell average vanishes.
Known answer: the primitive is `t sin x`. -/

example (t x : ℝ) : chPrimitive (fun s y => s * Real.cos y) t x = t * Real.sin x := by
  simp [chPrimitive, intervalIntegral.integral_const_mul, integral_cos]

example (t x : ℝ) :
    HasDerivAt (fun s => chCenteredPrimitive (2 * Real.pi) (fun s y => s * Real.cos y) s x)
      (Real.sin x) t :=
  ch_centered_primitive_time_deriv (2 * Real.pi) Real.two_pi_pos
    (fun s y => s * Real.cos y) (fun _ y => Real.cos y) (fun _ y => Real.sin y)
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))
    (Real.continuous_cos.comp continuous_snd) (Real.continuous_sin.comp continuous_snd)
    (fun s y => by simpa using (hasDerivAt_id s).mul_const (Real.cos y))
    (fun _ y => Real.hasDerivAt_sin y)
    (fun _ => by simp [integral_sin]) t x

end Coelestis.Microstructure
