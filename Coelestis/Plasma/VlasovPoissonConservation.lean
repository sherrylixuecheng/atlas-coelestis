import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Conservation balances for periodic one-dimensional Vlasov–Poisson (PL-05)

The space variable has period one and the electrostatic field has zero spatial mean. On a bounded
velocity interval with zero boundary distribution, the Vlasov equation
transports each differentiable function of the distribution. Integrating the
renormalized transport equation and canceling the boundary fluxes yields the
Casimir invariants, including total mass for the identity function.

For the energy balance, in units with unit mass, charge and electric permittivity, the current is the first
velocity moment of the distribution. Differentiated Poisson and continuity give
∂ₓ∂ₜE = -∂ₓj. Thus ∂ₜE + j is spatially constant, and its product with E integrates
to zero. The kinetic-energy moment gains ∫ E j, while differentiating the field
energy gives ∫ E ∂ₜE. Their sum is conserved. Temporal differentiation under the
field-energy integral and the kinetic moment identity are explicit hypotheses.
-/

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- Casimir conservation for classical periodic electrostatic Vlasov transport.
The velocity interval has zero distribution at both endpoints, and the derivative
of the phase integral is passed under both integrals. Taking `C = id` gives mass. -/
theorem vlasov_periodic_casimir_conserved
    {f ft fx fv : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {C : ℝ → ℝ} {a b : ℝ}
    (hC : Differentiable ℝ C)
    (hspace : ∀ t x v, HasDerivAt (fun y ↦ f t y v) (fx t x v) x)
    (hvelocity : ∀ t x v, HasDerivAt (f t x) (fv t x v) v)
    (hvlasov : ∀ t x v, ft t x v + v * fx t x v + E t x * fv t x v = 0)
    (hperiodic : ∀ t v, f t 1 v = f t 0 v)
    (hleft : ∀ t x, f t x a = 0) (hright : ∀ t x, f t x b = 0)
    (hspace_int : ∀ t v, IntervalIntegrable (fun x ↦ v * (deriv C (f t x v) * fx t x v))
      volume 0 1)
    (hfirst_int : ∀ t x, IntervalIntegrable (fun v ↦ v * (deriv C (f t x v) * fx t x v))
      volume a b)
    (hvelocity_int : ∀ t x, IntervalIntegrable
      (fun v ↦ E t x * (deriv C (f t x v) * fv t x v)) volume a b)
    (hproduct_int : ∀ t, IntegrableOn
      (fun p : ℝ × ℝ ↦ p.2 * (deriv C (f t p.1 p.2) * fx t p.1 p.2))
      (Set.uIoc 0 1 ×ˢ Set.uIoc a b))
    (htime : ∀ t, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f s x v))
      (∫ x in (0 : ℝ)..1, ∫ v in a..b, deriv C (f t x v) * ft t x v) t)
    (t s : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f t x v)) =
      (∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f s x v)) := by
  have hd (r : ℝ) :
      HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..1, ∫ v in a..b, C (f u x v)) 0 r := by
    let X : ℝ → ℝ → ℝ := fun x v ↦ v * (deriv C (f r x v) * fx r x v)
    let V : ℝ → ℝ → ℝ := fun x v ↦ E r x * (deriv C (f r x v) * fv r x v)
    have hX (v : ℝ) : (∫ x in (0 : ℝ)..1, X x v) = 0 := by
      have hdiff (x : ℝ) : HasDerivAt (fun y ↦ v * C (f r y v)) (X x v) x :=
        ((hC (f r x v)).hasDerivAt.comp x (hspace r x v)).const_mul v
      rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ hdiff x) (hspace_int r v),
        hperiodic, sub_self]
    have hV (x : ℝ) : (∫ v in a..b, V x v) = 0 := by
      have hdiff (v : ℝ) : HasDerivAt (fun w ↦ E r x * C (f r x w)) (V x v) v :=
        ((hC (f r x v)).hasDerivAt.comp v (hvelocity r x v)).const_mul (E r x)
      rw [integral_eq_sub_of_hasDerivAt (fun v _ ↦ hdiff v) (hvelocity_int r x),
        hleft, hright, sub_self]
    have hlocal (x : ℝ) :
        (∫ v in a..b, deriv C (f r x v) * ft r x v) = -(∫ v in a..b, X x v) := by
      calc
        _ = ∫ v in a..b, -(X x v + V x v) := by
          apply integral_congr
          intro v _
          change deriv C (f r x v) * ft r x v = -(X x v + V x v)
          dsimp [X, V]
          linear_combination deriv C (f r x v) * hvlasov r x v
        _ = _ := by
          rw [intervalIntegral.integral_neg, integral_add (hfirst_int r x) (hvelocity_int r x), hV, add_zero]
    have hzero : (∫ x in (0 : ℝ)..1, ∫ v in a..b, deriv C (f r x v) * ft r x v) = 0 := by
      calc
        _ = ∫ x in (0 : ℝ)..1, -(∫ v in a..b, X x v) :=
          integral_congr fun x _ ↦ hlocal x
        _ = 0 := by
          rw [intervalIntegral.integral_neg, intervalIntegral_intervalIntegral_swap (F := X) (a := 0) (b := 1) (c := a) (d := b) (hproduct_int r)]
          simp [hX]
    have h := htime r
    rw [hzero] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) t s

/-- At one time, differentiated Poisson and continuity imply that the electric field
does zero total work against the sum of the current and the temporal field derivative. -/
theorem vlasov_poisson_field_work_cancel {E Et j : ℝ → ℝ}
    (hmean : (∫ x in (0 : ℝ)..1, E x) = 0)
    (het : IntervalIntegrable (fun x ↦ E x * Et x) volume 0 1)
    (hj : IntervalIntegrable (fun x ↦ E x * j x) volume 0 1)
    (hgauss : ∀ x, HasDerivAt Et (-deriv j x) x)
    (hcurrent : Differentiable ℝ j) :
    (∫ x in (0 : ℝ)..1, E x * Et x) + (∫ x in (0 : ℝ)..1, E x * j x) = 0 := by
  let F : ℝ → ℝ := fun x ↦ Et x + j x
  have hd : ∀ x, HasDerivAt F 0 x := by
    intro x
    change HasDerivAt (Et + j) 0 x
    simpa only [neg_add_cancel] using (hgauss x).add (hcurrent x).hasDerivAt
  have hconst : ∀ x, F x = F 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hd y).differentiableAt)
      (fun y ↦ (hd y).deriv) x 0
  rw [← integral_add het hj]
  calc
    _ = ∫ x in (0 : ℝ)..1, E x * F 0 := by
      apply integral_congr
      intro x _
      change E x * Et x + E x * j x = E x * F 0
      rw [← mul_add, ← hconst x]
    _ = 0 := by rw [intervalIntegral.integral_mul_const, hmean, zero_mul]

/-- Kinetic plus electrostatic energy is constant when the moment and field
differentiation identities hold throughout time. -/
theorem vlasov_poisson_total_energy_conserved {K : ℝ → ℝ} {E Et j : ℝ → ℝ → ℝ}
    (hmean : ∀ t, (∫ x in (0 : ℝ)..1, E t x) = 0)
    (het : ∀ t, IntervalIntegrable (fun x ↦ E t x * Et t x) volume 0 1)
    (hj : ∀ t, IntervalIntegrable (fun x ↦ E t x * j t x) volume 0 1)
    (hgauss : ∀ t x, HasDerivAt (Et t) (-deriv (j t) x) x)
    (hcurrent : ∀ t, Differentiable ℝ (j t))
    (hkinetic : ∀ t, HasDerivAt K (∫ x in (0 : ℝ)..1, E t x * j t x) t)
    (hfield : ∀ t, HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, E s x ^ 2 / 2)
      (∫ x in (0 : ℝ)..1, E t x * Et t x) t)
    (t s : ℝ) :
    K t + (∫ x in (0 : ℝ)..1, E t x ^ 2 / 2) =
      K s + (∫ x in (0 : ℝ)..1, E s x ^ 2 / 2) := by
  have hd (r : ℝ) : HasDerivAt (fun u ↦ K u + ∫ x in (0 : ℝ)..1, E u x ^ 2 / 2) 0 r := by
    have hwork := vlasov_poisson_field_work_cancel (hmean r) (het r) (hj r)
      (hgauss r) (hcurrent r)
    have hd := (hkinetic r).add (hfield r)
    have hwork' : (∫ x in (0 : ℝ)..1, E r x * j r x) + (∫ x in (0 : ℝ)..1, E r x * Et r x) = 0 :=
      (add_comm _ _).trans hwork
    rw [hwork'] at hd
    exact hd
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
    (fun r ↦ (hd r).deriv) t s

end Coelestis.Plasma
