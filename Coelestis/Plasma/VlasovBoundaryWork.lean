import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Kinetic work with a nonzero velocity-boundary flux (PL-37)

Theory: in one-dimensional periodic Vlasov transport the kinetic energy changes by the work of
the field on the current, provided no particles sit at the ends of the velocity interval.
Setting: PL-37 without the vanishing endpoint values; the field is prescribed.
Proved: the general identity with the boundary flux `∫ E [v² f / 2]`, the exact condition for
the work identity, and a counterexample with a uniform distribution.
Proof sketch: spatial periodicity removes the spatial flux; integration by parts in velocity
keeps the endpoint values.
Not covered: a field tied to the distribution by Poisson's equation (paper example only).
Catalogue id: PL-37. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory intervalIntegral

/-- Kinetic-energy flux carried out of the velocity interval `[a, b]` by the field. -/
noncomputable def velocityBoundaryFlux (f : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, E x * (b ^ 2 / 2 * f x b - a ^ 2 / 2 * f x a)

/-- PL-37 without endpoint conditions: field work minus the velocity-boundary flux. -/
theorem vlasov_periodic_kinetic_work_with_flux
    {f ft fx fv : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {K : ℝ → ℝ} {a b t : ℝ}
    (hSpace : ∀ x v, HasDerivAt (fun y ↦ f y v) (fx x v) x)
    (hVelocity : ∀ x v, HasDerivAt (f x) (fv x v) v)
    (hVlasov : ∀ x v, ft x v + v * fx x v + E x * fv x v = 0)
    (hPeriodic : ∀ v, f 1 v = f 0 v)
    (hSpaceInt : ∀ v, IntervalIntegrable (fun x ↦ v ^ 3 / 2 * fx x v) volume 0 1)
    (hFirstInt : ∀ x, IntervalIntegrable (fun v ↦ v ^ 3 / 2 * fx x v) volume a b)
    (hVelInt : ∀ x, IntervalIntegrable (fun v ↦ v ^ 2 / 2 * fv x v) volume a b)
    (hCurInt : ∀ x, IntervalIntegrable (fun v ↦ v * f x v) volume a b)
    (hProductInt : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 ^ 3 / 2 * fx p.1 p.2)
      (Set.uIoc 0 1 ×ˢ Set.uIoc a b))
    (hFluxInt : IntervalIntegrable (fun x ↦ ∫ v in a..b, v ^ 3 / 2 * fx x v) volume 0 1)
    (hWorkInt : IntervalIntegrable (fun x ↦ E x * ∫ v in a..b, v * f x v) volume 0 1)
    (hBoundaryInt : IntervalIntegrable
      (fun x ↦ E x * (b ^ 2 / 2 * f x b - a ^ 2 / 2 * f x a)) volume 0 1)
    (hTime : HasDerivAt K (∫ x in (0 : ℝ)..1, ∫ v in a..b, v ^ 2 / 2 * ft x v) t) :
    HasDerivAt K ((∫ x in (0 : ℝ)..1, E x * ∫ v in a..b, v * f x v) -
      velocityBoundaryFlux f E a b) t := by
  let X : ℝ → ℝ → ℝ := fun x v ↦ v ^ 3 / 2 * fx x v
  have hSpaceZero (v : ℝ) : (∫ x in (0 : ℝ)..1, X x v) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hSpace x v).const_mul (v ^ 3 / 2)) (hSpaceInt v),
      hPeriodic, sub_self]
  have hVelocityWork (x : ℝ) : (∫ v in a..b, v ^ 2 / 2 * fv x v) =
      (b ^ 2 / 2 * f x b - a ^ 2 / 2 * f x a) - ∫ v in a..b, v * f x v := by
    have hDeriv (v : ℝ) : HasDerivAt (fun w ↦ w ^ 2 / 2 * f x w)
        (v * f x v + v ^ 2 / 2 * fv x v) v := by
      apply (((hasDerivAt_id v).pow 2).div_const 2 |>.mul (hVelocity x v)).congr_deriv
      norm_num [id]
    have hInt := integral_eq_sub_of_hasDerivAt (fun v _ ↦ hDeriv v)
      ((hCurInt x).add (hVelInt x))
    rw [integral_add (hCurInt x) (hVelInt x)] at hInt
    linarith
  have hLocal (x : ℝ) : (∫ v in a..b, v ^ 2 / 2 * ft x v) =
      -(∫ v in a..b, X x v) + (E x * (∫ v in a..b, v * f x v) -
        E x * (b ^ 2 / 2 * f x b - a ^ 2 / 2 * f x a)) := by
    calc
      _ = ∫ v in a..b, -(X x v + E x * (v ^ 2 / 2 * fv x v)) := by
        apply integral_congr
        intro v _
        dsimp [X]
        linear_combination (v ^ 2 / 2) * hVlasov x v
      _ = _ := by
        rw [intervalIntegral.integral_neg, integral_add (hFirstInt x) ((hVelInt x).const_mul (E x)),
          intervalIntegral.integral_const_mul, hVelocityWork]
        ring
  have hSpacePhase : (∫ x in (0 : ℝ)..1, ∫ v in a..b, X x v) = 0 := by
    rw [intervalIntegral_intervalIntegral_swap (F := X) (a := 0) (b := 1)
      (c := a) (d := b) hProductInt]
    simp [hSpaceZero]
  have hNeg : IntervalIntegrable (fun x ↦ -(∫ v in a..b, X x v)) volume 0 1 := hFluxInt.neg
  refine hTime.congr_deriv ?_
  rw [integral_congr (fun x _ ↦ hLocal x), integral_add hNeg (hWorkInt.sub hBoundaryInt),
    intervalIntegral.integral_neg, hSpacePhase, neg_zero, zero_add,
    intervalIntegral.integral_sub hWorkInt hBoundaryInt, velocityBoundaryFlux]

/-- Given the general identity, the PL-37 conclusion holds exactly when the flux vanishes. -/
theorem kinetic_work_iff_boundaryFlux_zero {f : ℝ → ℝ → ℝ} {E K : ℝ → ℝ} {a b t W : ℝ}
    (hWork : HasDerivAt K (W - velocityBoundaryFlux f E a b) t) :
    HasDerivAt K W t ↔ velocityBoundaryFlux f E a b = 0 := by
  constructor
  · intro h
    linarith [h.unique hWork]
  · intro h
    rwa [h, sub_zero] at hWork

/-- PL-37 fails without vanishing endpoint values: a uniform distribution in a unit field is
stationary, its kinetic energy is constant, and the stated work is `1/2`. -/
theorem vlasov_kinetic_work_counterexample :
    ∃ (f ft fx fv : ℝ → ℝ → ℝ) (E K : ℝ → ℝ),
      (∀ x v, HasDerivAt (fun y ↦ f y v) (fx x v) x) ∧
      (∀ x v, HasDerivAt (f x) (fv x v) v) ∧
      (∀ x v, ft x v + v * fx x v + E x * fv x v = 0) ∧
      (∀ v, f 1 v = f 0 v) ∧ (∀ x v, 0 ≤ f x v) ∧
      HasDerivAt K (∫ x in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, v ^ 2 / 2 * ft x v) 0 ∧
      (∫ x in (0 : ℝ)..1, E x * ∫ v in (0 : ℝ)..1, v * f x v) = 1 / 2 ∧
      ¬ HasDerivAt K (∫ x in (0 : ℝ)..1, E x * ∫ v in (0 : ℝ)..1, v * f x v) 0 := by
  have hWork : (∫ _x in (0 : ℝ)..1, (1 : ℝ) * ∫ v in (0 : ℝ)..1, v * (1 : ℝ)) = 1 / 2 := by
    simp only [mul_one, one_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hStill : HasDerivAt (fun _ : ℝ => (1 / 6 : ℝ)) 0 0 := hasDerivAt_const _ _
  refine ⟨fun _ _ => 1, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 1, fun _ => 1 / 6,
    fun x _ => hasDerivAt_const x _, fun _ v => hasDerivAt_const v _, fun _ _ => by ring,
    fun _ => rfl, fun _ _ => zero_le_one, by simpa using hStill, hWork, ?_⟩
  intro h
  rw [hWork] at h
  have hValue := h.unique hStill
  norm_num at hValue

end Coelestis.Plasma
