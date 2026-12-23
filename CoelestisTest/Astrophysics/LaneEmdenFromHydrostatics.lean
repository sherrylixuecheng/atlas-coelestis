import Coelestis.Astrophysics.LaneEmdenFromHydrostatics

/-!
# Tests for AC-38 (an extension of AC-13): Lane–Emden equation from hydrostatics and a polytrope

Non-vacuity for AC-38 (an extension of AC-13): the `n = 1` polytrope built by AC-13.5 from
AC-01's `sinc` solution, with `G = 1`, `α = 1`, `ρ_c = 1`, `K = 2π` (so `P_c = K ρ_c² = 2π`) and
radius `π`, satisfies every field of `IsPolytropicHydrostaticStar`; the derived theorems then
apply to it.
Known answers: the centre value recovers `sinc 0 = 1`, the derived mass function at `ξ` is the
AC-13.5 mass function, and the length-scale field fixes `α = 1` for these constants
(`α = 2` is rejected).
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics.Test

open Real Set

/-- The `n = 1` (`sinc`) polytrope as a polytropic hydrostatic star. -/
private theorem sincPolytrope :
    IsPolytropicHydrostaticStar 1 (1 * π) (fun r => 1 * sinc (r / 1) ^ 1)
      (fun r => 2 * π * sinc (r / 1) ^ (1 + 1))
      (fun r => -(4 * π * 1 ^ 3 * 1 * ((r / 1) ^ 2 * deriv sinc (r / 1))))
      1 (2 * π) 1 1 π sinc where
  hydrostatic := sinc_isLaneEmdenSolution.isHydrostaticStar one_pos pi_pos sinc_surface.1
    (by push_cast; ring)
  index_pos := one_pos
  constant_pos := by positivity
  centralDensity_pos := one_pos
  gravity_pos := one_pos
  scale_pos := one_pos
  scale_sq := by
    rw [Real.one_rpow, eq_div_iff (by positivity)]
    ring
  radius := rfl
  polytrope := by
    intro r _
    show 2 * π * sinc (r / 1) ^ (1 + 1) = 2 * π * (1 * sinc (r / 1) ^ 1) ^ (1 + 1 / 1 : ℝ)
    rw [show (1 + 1 / 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  density := by
    intro ξ _
    simp [Real.rpow_one]
  centre_density := by simp
  theta_pos := fun ξ hξ => sinc_pos (by rw [abs_of_pos hξ.1]; exact hξ.2)

/-- The derived Lane–Emden equation holds for `sinc` on `(0, π)`. -/
example {ξ : ℝ} (hξ : ξ ∈ Ioo 0 π) :
    deriv (deriv sinc) ξ + 2 / ξ * deriv sinc ξ + sinc ξ ^ (1 : ℝ) = 0 :=
  sincPolytrope.laneEmden_ode hξ

/-- Known answer: the centre value is `sinc 0 = 1`. -/
example : sinc 0 = 1 := sincPolytrope.centre_value (by simp)

/-- The centre slope is `0` from the right. -/
example : HasDerivWithinAt sinc 0 (Ici 0) 0 := sincPolytrope.centre_slope (by simp)

/-- Known answer: with `α = ρ_c = 1` the derived mass function is `−4π ξ² θ'(ξ)`. -/
example {ξ : ℝ} (hξ : ξ ∈ Ioo 0 π) :
    -(4 * π * 1 ^ 3 * 1 * ((1 * ξ / 1) ^ 2 * deriv sinc (1 * ξ / 1))) =
      -(4 * π * 1 ^ 3 * 1 * (ξ ^ 2 * deriv sinc ξ)) :=
  sincPolytrope.mass_eq hξ

/-- The length-scale field is not vacuous: with the same constants `α = 2` is rejected. -/
example (ρ P m θ : ℝ → ℝ) : ¬ IsPolytropicHydrostaticStar 1 (2 * π) ρ P m 1 (2 * π) 1 2 π θ := by
  intro h
  have hs := h.scale_sq
  rw [Real.one_rpow, eq_div_iff (by positivity)] at hs
  nlinarith [pi_pos]

end Coelestis.Astrophysics.Test
