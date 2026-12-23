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
  sorry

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
  sorry

end Coelestis.Microstructure
