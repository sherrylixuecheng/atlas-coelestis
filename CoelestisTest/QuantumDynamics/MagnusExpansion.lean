import Coelestis.QuantumDynamics.MagnusExpansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for QD-17

The time-dependent generator tI on a two-dimensional space witnesses pairwise
commutation and tests the integrated generator against a closed-form value. The generator is
fed to `magnusFirst_solves_of_commute`, which with the closed form gives the derivative of the
propagator at `t = 1`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics.MagnusExpansionTest

open Coelestis.QuantumDynamics NormedSpace
open scoped Matrix.Norms.Operator

private noncomputable def generator (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  t • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private theorem generator_continuous : Continuous generator :=
  continuous_id.smul continuous_const

private theorem generator_commute (s t : ℝ) : Commute (generator s) (generator t) :=
  ((Commute.refl (1 : Matrix (Fin 2) (Fin 2) ℂ)).smul_left s).smul_right t

private theorem magnus_one :
    magnusFirst generator 1 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [magnusFirst]
  change (∫ s in (0 : ℝ)..1, s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [intervalIntegral.integral_smul_const, integral_id]
  norm_num

-- Through the theorem: the propagator starts at the identity ...
example : exp (magnusFirst generator 0) = 1 :=
  (magnusFirst_solves_of_commute generator generator_continuous generator_commute).1

-- ... and at `t = 1` its derivative is `A(1) exp(Ω(1)) = exp(½ · 1)`.
example : HasDerivAt (fun s => exp (magnusFirst generator s))
    (exp ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) 1 := by
  have h := (magnusFirst_solves_of_commute generator generator_continuous generator_commute).2 1
  rwa [magnus_one, show generator 1 = 1 by simp [generator], one_mul] at h

end Coelestis.QuantumDynamics.MagnusExpansionTest
