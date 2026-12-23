import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

/-!
# Kinetic work in one-dimensional periodic Vlasov transport (PL-37)

Use a classical solution with position of period one, a bounded velocity
interval with vanishing distribution at both endpoints, and unit mass and
charge. The time derivative is supplied under the phase-space integral.
Spatial periodicity cancels the spatial kinetic-energy flux. Integration by
parts in velocity produces the work of the self-consistent or prescribed
electric field against the current. This proves the kinetic-work hypothesis
in PL-25 in the same geometry.
-/

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- The time derivative of the integrated kinetic energy equals ∫ E j, with
the current j given by the first velocity moment. -/
theorem vlasov_periodic_kinetic_work
    {f ft fx fv : ℝ → ℝ → ℝ} {E : ℝ → ℝ}
    {K : ℝ → ℝ} {a b t : ℝ}
    (hspace : ∀ x v, HasDerivAt (fun y ↦ f y v) (fx x v) x)
    (hvelocity : ∀ x v, HasDerivAt (f x) (fv x v) v)
    (hvlasov : ∀ x v, ft x v + v * fx x v + E x * fv x v = 0)
    (hperiodic : ∀ v, f 1 v = f 0 v)
    (hleft : ∀ x, f x a = 0) (hright : ∀ x, f x b = 0)
    (hspaceInt : ∀ v, IntervalIntegrable (fun x ↦ v ^ 3 / 2 * fx x v) volume 0 1)
    (hfirstInt : ∀ x, IntervalIntegrable (fun v ↦ v ^ 3 / 2 * fx x v) volume a b)
    (hvelInt : ∀ x, IntervalIntegrable (fun v ↦ v ^ 2 / 2 * fv x v) volume a b)
    (hcurInt : ∀ x, IntervalIntegrable (fun v ↦ v * f x v) volume a b)
    (hproductInt : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 ^ 3 / 2 * fx p.1 p.2)
      (Set.uIoc 0 1 ×ˢ Set.uIoc a b))
    (hfluxInt : IntervalIntegrable (fun x ↦ ∫ v in a..b, v ^ 3 / 2 * fx x v) volume 0 1)
    (hworkInt : IntervalIntegrable (fun x ↦ E x * ∫ v in a..b, v * f x v) volume 0 1)
    (htime : HasDerivAt K (∫ x in (0 : ℝ)..1, ∫ v in a..b, v ^ 2 / 2 * ft x v) t) :
    HasDerivAt K (∫ x in (0 : ℝ)..1, E x * ∫ v in a..b, v * f x v) t := by
  let X : ℝ → ℝ → ℝ := fun x v ↦ v ^ 3 / 2 * fx x v
  have hspaceZero (v : ℝ) : (∫ x in (0 : ℝ)..1, X x v) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hspace x v).const_mul (v ^ 3 / 2)) (hspaceInt v),
      hperiodic, sub_self]
  have hvelocityWork (x : ℝ) :
      (∫ v in a..b, v ^ 2 / 2 * fv x v) = -(∫ v in a..b, v * f x v) := by
    have hderiv (v : ℝ) :
        HasDerivAt (fun w ↦ w ^ 2 / 2 * f x w)
          (v * f x v + v ^ 2 / 2 * fv x v) v := by
      apply (((hasDerivAt_id v).pow 2).div_const 2 |>.mul (hvelocity x v)).congr_deriv
      norm_num [id]
    have hint := integral_eq_sub_of_hasDerivAt (fun v _ ↦ hderiv v)
      ((hcurInt x).add (hvelInt x))
    rw [integral_add (hcurInt x) (hvelInt x), hleft, hright, mul_zero, mul_zero, sub_self] at hint
    linarith
  have hlocal (x : ℝ) :
      (∫ v in a..b, v ^ 2 / 2 * ft x v) =
        -(∫ v in a..b, X x v) + E x * ∫ v in a..b, v * f x v := by
    calc
      _ = ∫ v in a..b, -(X x v + E x * (v ^ 2 / 2 * fv x v)) := by
        apply integral_congr
        intro v _
        dsimp [X]
        linear_combination (v ^ 2 / 2) * hvlasov x v
      _ = _ := by
        rw [intervalIntegral.integral_neg, integral_add (hfirstInt x) ((hvelInt x).const_mul (E x)),
          intervalIntegral.integral_const_mul, hvelocityWork]
        ring
  have hspacePhase :
      (∫ x in (0 : ℝ)..1, ∫ v in a..b, X x v) = 0 := by
    rw [intervalIntegral_intervalIntegral_swap (F := X) (a := 0) (b := 1)
      (c := a) (d := b) hproductInt]
    simp [hspaceZero]
  have hneg : IntervalIntegrable (fun x ↦ -(∫ v in a..b, X x v)) volume 0 1 :=
    hfluxInt.neg
  refine htime.congr_deriv ?_
  rw [integral_congr (fun x _ ↦ hlocal x), integral_add hneg hworkInt,
    intervalIntegral.integral_neg, hspacePhase, neg_zero, zero_add]

end Coelestis.Plasma
