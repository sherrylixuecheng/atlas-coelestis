import Mathlib

/-!
# QF-27 · Nonlinear one-coordinate Faddeev–Popov slice

For a continuously differentiable, strictly increasing orbit coordinate,
the local Jacobian gives the signed change of variables on a compact
orbit segment. An interior zero with opposite endpoint signs is the
unique slice crossing. This covers a single real orbit parameter and
does not construct ghost integration or address multiple gauge copies.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The endpoint images and the derivative give the finite-interval orbit insertion. -/
theorem monotone_gauge_slice_jacobian (F F' w : ℝ → ℝ) (a b : ℝ)
    (hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (F' t) t)
    (hF' : Continuous F') (hw : Continuous w) :
    (∫ t in a..b, F' t * w (F t)) = ∫ y in F a..F b, w y := by
  simpa [Function.comp_apply, mul_comm] using
    intervalIntegral.integral_comp_mul_deriv hF hF'.continuousOn hw

/-- A strictly monotone gauge crosses zero exactly once between opposite signs. -/
theorem monotone_gauge_slice_unique (F : ℝ → ℝ) (a b : ℝ)
    (hab : a ≤ b) (hc : ContinuousOn F (Set.Icc a b))
    (hm : StrictMonoOn F (Set.Icc a b)) (ha : F a < 0) (hb : 0 < F b) :
    ∃! t, t ∈ Set.Icc a b ∧ F t = 0 := by
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb.le⟩
  exact ⟨t, ⟨ht, hzero⟩, fun u hu => hm.injOn hu.1 ht (hu.2.trans hzero.symm)⟩

end Coelestis.QuantumFieldTheory
