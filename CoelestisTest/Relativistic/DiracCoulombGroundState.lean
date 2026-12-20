import Coelestis.Relativistic.DiracCoulombGroundState

/-!
Tests for the explicit Dirac–Coulomb 1s₁/₂ state (RQ-15, extension of RQ-03).
Non-vacuity: `ħ = c = m = 1`, `Zα = 3/5` meets every hypothesis. Known answers:
`γ(3/5) = 4/5`, `λ = 3/5`, and the small-component coefficient is `1/3`.
-/

set_option autoImplicit false

namespace Coelestis.Relativistic

open Real MeasureTheory Set

/-- Non-vacuity witness: all hypotheses hold together and the state solves the system. -/
example :
    IsRadialDiracSolution 1 1 1 (groundEnergy 1 1 (3 / 5)) (-1)
        (radialCoulombPotential 1 1 (3 / 5)) (groundLarge 1 1 1 (3 / 5))
        (groundSmall 1 1 1 (3 / 5)) ∧
      IntegrableOn (fun r => r ^ 2 * groundSmall 1 1 1 (3 / 5) r ^ 2) (Ioi 0) ∧
      groundEnergy 1 1 (3 / 5) < 1 * 1 ^ 2 :=
  ⟨diracCoulomb_ground_solves one_pos (by norm_num) (by norm_num),
    groundSmall_sq_integrable one_pos one_pos one_pos (by norm_num) (by norm_num),
    groundEnergy_lt_rest one_pos one_pos (by norm_num) (by norm_num)⟩

/-- Known answer: `γ = √(1 - 9/25) = 4/5` at `Zα = 3/5`. -/
example : diracGamma (3 / 5) = 4 / 5 := by
  unfold diracGamma
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

/-- Known answer: `λ = m c Zα / ħ = 3/5` for `ħ = c = m = 1`. -/
example : groundDecay 1 1 1 (3 / 5) = 3 / 5 := by
  unfold groundDecay
  norm_num

/-- Known answer: the small-component coefficient `√((1-γ)/(1+γ))` is `1/3` at `Zα = 3/5`. -/
example : sqrt ((1 - diracGamma (3 / 5)) / (1 + diracGamma (3 / 5))) = 1 / 3 := by
  have hγ : diracGamma (3 / 5) = 4 / 5 := by
    unfold diracGamma
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  rw [groundSmall_coeff_eq (by norm_num) (by norm_num), hγ]
  norm_num

end Coelestis.Relativistic
