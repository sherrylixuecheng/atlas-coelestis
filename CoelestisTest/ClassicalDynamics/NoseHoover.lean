import Coelestis.ClassicalDynamics.NoseHoover

/-! MD-07 checks in one physical degree of freedom. -/

open Coelestis.ClassicalDynamics MeasureTheory

-- The flux vanishes for a differentiable potential at a point with nonzero friction.
example :
    noseHooverFluxDiv 1 2 1 (fun _ => 0)
      (noseHooverDensity 1 2 1 (fun _ => 0))
      (0 : EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 2) 3 = 0 :=
  noseHoover_fluxDiv_eq_zero (by norm_num) (by norm_num) (by norm_num)
    (differentiable_const 0) _ _ _

-- At zero physical energy, β = 2 and Q = 1 give the standard Gaussian integral.
example :
    (∫ ξ : ℝ, noseHooverDensity 1 2 1 (fun _ => 0)
      (0 : EuclideanSpace ℝ (Fin 1)) 0 ξ) = Real.sqrt Real.pi := by
  rw [noseHoover_integral_thermostat]
  norm_num [langevinGibbsEuclid, langevinHamiltonianEuclid]
