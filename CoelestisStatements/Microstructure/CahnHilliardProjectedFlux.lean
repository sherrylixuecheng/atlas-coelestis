import Mathlib
import CoelestisStatements.PhaseTransformations.CahnHilliardEnergy
import CoelestisStatements.Microstructure.KohnOttoAveragedCoarsening

/-!
# MK-15 · A projected flux bound for smooth periodic Cahn–Hilliard flow

In one spatial dimension with unit mobility, PT-12 supplies the derivative of
the total free energy. Completing a square bounds any projection of the
chemical-potential gradient onto a test function of L² norm at most one.
This supplies the dissipation inequality in the scalar Kohn–Otto estimate
when the length rate has that representation. The length representation and
the spatial interpolation bound remain explicit hypotheses.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure
open Coelestis.PhaseTransformations Set Function MeasureTheory

/-- Dual estimate on an interval, without dividing by the test norm. -/
theorem flux_projection_sq_le {D : ℝ} (hD : 0 ≤ D)
    (j g : ℝ → ℝ) (hj : Continuous j) (hg : Continuous g)
    (hn : (∫ x in (0 : ℝ)..D, g x ^ 2) ≤ 1) :
    (∫ x in (0 : ℝ)..D, j x * g x) ^ 2 ≤ ∫ x in (0 : ℝ)..D, j x ^ 2 := by
  let r := ∫ x in (0 : ℝ)..D, j x * g x
  have hs : 0 ≤ ∫ x in (0 : ℝ)..D,
      j x ^ 2 - (2 * r) * (j x * g x) + r ^ 2 * g x ^ 2 := by
    apply intervalIntegral.integral_nonneg_of_forall hD
    intro x
    nlinarith [sq_nonneg (j x - r * g x)]
  have hJ : IntervalIntegrable (fun x => j x ^ 2) volume 0 D :=
    (hj.pow 2).intervalIntegrable _ _
  have hJG : IntervalIntegrable (fun x => (2 * r) * (j x * g x)) volume 0 D :=
    (continuous_const.mul (hj.mul hg)).intervalIntegrable _ _
  have hG : IntervalIntegrable (fun x => r ^ 2 * g x ^ 2) volume 0 D :=
    (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hJ.sub hJG) hG, intervalIntegral.integral_sub hJ hJG,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hs
  have h := mul_le_mul_of_nonneg_left hn (sq_nonneg r)
  change 0 ≤ (∫ x in (0 : ℝ)..D, j x ^ 2) - 2 * r * r +
    r ^ 2 * (∫ x in (0 : ℝ)..D, g x ^ 2) at hs
  change r ^ 2 ≤ _
  nlinarith

/-- The time-integrated estimate for unit mobility, conditional on spatial
interpolation and the length derivative being a normalized flux projection. -/
theorem cahnHilliard_projected_coarsening {D T κ : ℝ} (hD : 0 < D)
    (hT : 0 ≤ T) {c : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hC : ContDiff ℝ 4 (uncurry c)) (hf : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + D) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      deriv (deriv (cahnHilliardPotential f κ c t)) x)
    (L : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hj : ∀ t ∈ Icc 0 T, Continuous (deriv (cahnHilliardPotential f κ c t)))
    (hg : ∀ t ∈ Icc 0 T, Continuous (g t))
    (hn : ∀ t ∈ Icc 0 T, (∫ x in (0 : ℝ)..D, g t x ^ 2) ≤ 1)
    (hL : ∀ t ∈ Icc 0 T, HasDerivAt L
      (∫ x in (0 : ℝ)..D, deriv (cahnHilliardPotential f κ c t) x * g t x) t)
    (hE : ∀ t ∈ Icc 0 T, 0 < cahnHilliardEnergy f κ D c t)
    (hInt : ∀ t ∈ Icc 0 T, 1 ≤ cahnHilliardEnergy f κ D c t * L t)
    (hlong : 128 * L 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T, cahnHilliardEnergy f κ D c t ^ 2) ^ 3 := by
  let j := fun t => deriv (cahnHilliardPotential f κ c t)
  let e := fun t => -(∫ x in (0 : ℝ)..D, j t x ^ 2)
  let l := fun t => ∫ x in (0 : ℝ)..D, j t x * g t x
  have hd (t : ℝ) : HasDerivAt (cahnHilliardEnergy f κ D c) (e t) t := by
    simpa only [one_mul, e, j] using
      hasDerivAt_cahnHilliardEnergy_of_contDiff (M := 1) (κ := κ) hC hf hPer
        (fun s x => by rw [one_mul]; exact hPDE s x) t
  refine kohnOtto_time_integral_sq hT _ L e l
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt)
    hE hInt ?_ (fun t _ => hd t) hL hlong
  intro t ht
  simpa only [e, neg_neg] using
    flux_projection_sq_le hD.le (j t) (g t) (hj t ht) (hg t ht) (hn t ht)

end Coelestis.Microstructure
