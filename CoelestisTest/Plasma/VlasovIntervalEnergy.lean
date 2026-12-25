import Coelestis.Plasma.VlasovIntervalEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for PL-25 · Energy conservation with the kinetic step derived

* Known answers: for `f = v(1 - v)` on `[0, 1]`, current `1/12` and kinetic energy `1/40`.
* Non-vacuity: the stationary uniform profile with zero field satisfies every hypothesis of
  `vlasov_interval_poisson_energy_conserved`.
-/

set_option autoImplicit false

namespace CoelestisTest.Plasma.VlasovIntervalEnergy

open Coelestis.Plasma MeasureTheory intervalIntegral

/-- Known answer: on `[0, 1]` the profile `f = v(1 - v)` carries current `∫₀¹ v²(1 - v) = 1/12`. -/
example (t x : ℝ) : vlasovIntervalCurrent (fun _ _ v => v * (1 - v)) 0 1 t x = 1 / 12 := by
  have h : (fun v : ℝ => v * (v * (1 - v))) = fun v => v ^ 2 - v ^ 3 := by
    funext v; ring
  simp only [vlasovIntervalCurrent, h]
  rw [intervalIntegral.integral_sub ((continuous_pow 2).intervalIntegrable 0 1)
    ((continuous_pow 3).intervalIntegrable 0 1), integral_pow, integral_pow]
  norm_num

/-- Known answer: the kinetic energy of the same profile is `∫₀¹ v³(1 - v)/2 = 1/40`. -/
example (t : ℝ) : vlasovIntervalKinetic (fun _ _ v => v * (1 - v)) 0 1 t = 1 / 40 := by
  have h : (fun v : ℝ => v ^ 2 / 2 * (v * (1 - v))) = fun v => v ^ 3 / 2 - v ^ 4 / 2 := by
    funext v; ring
  have hin : (∫ v in (0 : ℝ)..1, v ^ 3 / 2 - v ^ 4 / 2) = 1 / 40 := by
    rw [intervalIntegral.integral_sub (((continuous_pow 3).div_const 2).intervalIntegrable 0 1)
      (((continuous_pow 4).div_const 2).intervalIntegrable 0 1), intervalIntegral.integral_div,
      intervalIntegral.integral_div, integral_pow, integral_pow]
    norm_num
  simp only [vlasovIntervalKinetic, h, hin, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Non-vacuity: the stationary, spatially uniform profile `f = v(1 - v)` on `[0, 1]` with zero
field satisfies every hypothesis of the energy theorem. -/
example (t s : ℝ) :
    vlasovIntervalKinetic (fun _ _ v => v * (1 - v)) 0 1 t +
        (∫ x in (0 : ℝ)..1, (fun _ _ => (0 : ℝ)) t x ^ 2 / 2) =
      vlasovIntervalKinetic (fun _ _ v => v * (1 - v)) 0 1 s +
        (∫ x in (0 : ℝ)..1, (fun _ _ => (0 : ℝ)) s x ^ 2 / 2) := by
  refine vlasov_interval_poisson_energy_conserved (f := fun _ _ v => v * (1 - v))
    (ft := fun _ _ _ => 0) (fx := fun _ _ _ => 0) (fv := fun _ _ v => 1 - 2 * v)
    (E := fun _ _ => 0) (Et := fun _ _ => 0) (a := 0) (b := 1)
    (by fun_prop) continuous_const continuous_const (by fun_prop) continuous_const
    continuous_const (fun _ _ _ => hasDerivAt_const _ _) (fun _ _ _ => hasDerivAt_const _ _)
    ?_ (fun _ _ _ => by ring) (fun _ _ => rfl) (fun _ _ => by ring) (fun _ _ => by ring)
    (fun _ _ => hasDerivAt_const _ _) (fun _ => by simp) ?_ t s
  · intro _ _ v
    have h := (hasDerivAt_id v).mul ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v))
    exact h.congr_deriv (by simp; ring)
  · intro r x
    have hc : vlasovIntervalCurrent (fun _ _ v => v * (1 - v)) 0 1 r =
        fun _ => ∫ v in (0 : ℝ)..1, v * (v * (1 - v)) := rfl
    rw [hc, deriv_const, neg_zero]
    exact hasDerivAt_const _ _

end CoelestisTest.Plasma.VlasovIntervalEnergy
