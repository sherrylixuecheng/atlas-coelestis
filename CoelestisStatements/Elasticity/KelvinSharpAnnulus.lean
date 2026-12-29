import CoelestisStatements.Elasticity.KelvinStressPointSource
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EA-21 · Kelvin stress balance on a sharp annulus

For the three-dimensional isotropic Kelvin displacement with μ > 0, ν < 1/2
and (1 − 2ν) λ = 2μν, integrate one row of the actual Fréchet stress against
the gradient of an arbitrary C¹ scalar test on the annulus 0 < a < ‖x‖ < b.
The result is the two weighted traction integrals, with the inner sphere
oriented toward the pole and the outer sphere oriented away from it.

A smooth cutoff of each exterior region turns the punctured weak balance
into a volume integral and a weighted traction layer. The layers have unit
mass and converge to their boundary traces. Subtraction gives the exact
annulus identity. The statement concerns concentric spheres about the pole.
-/

set_option autoImplicit false
open MeasureTheory Metric Set

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₃" => (fun j : Fin 3 => (EuclideanSpace.single j 1 : E₃))

/-- The stress-gradient pairing on a sharp Kelvin annulus equals the
outer weighted flux minus the inner weighted flux. -/
theorem kelvin_frechet_stress_sharp_annulus (μ lam ν a b : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (φ : E₃ → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin 3) :
    IntegrableOn (fun x : E₃ => ∑ j, kelvinFrechetStress μ lam ν F x i j *
      fderiv ℝ φ x (e₃ j)) ((fun x : E₃ => ‖x‖) ⁻¹' Ioo a b) ∧
      (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b,
        ∑ j, kelvinFrechetStress μ lam ν F x i j * fderiv ℝ φ x (e₃ j)) =
        kelvinWeightedSurfaceFlux μ lam ν b F φ i -
          kelvinWeightedSurfaceFlux μ lam ν a F φ i := by
  sorry

end Coelestis.Elasticity
