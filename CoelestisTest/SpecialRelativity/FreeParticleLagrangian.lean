import Coelestis.SpecialRelativity.FreeParticleLagrangian

/-!
# Tests for the free relativistic particle Lagrangian (SR-06 extension)

1. **The hypotheses can hold together** (the statements are not vacuous): with `c = 1`, `m = 1`, the
   velocity `u⃗ = (3/5, 0, 0)` has `|u⃗| = 3/5 < c`, and the constant curve `t ↦ u⃗` satisfies the
   free Euler–Lagrange hypothesis of `freeLagrangian_eulerLagrange_free`.
2. **Known answers** (the 3-4-5 particle, `m = c = 1`): `L(u⃗) = -√(1 - 9/25) = -4/5`, `L(0) = -mc²`,
   `|∇L(u⃗)| = γ|u⃗| = (5/4)(3/5) = 3/4`, and the energy function equals `γ = 5/4`.
-/

namespace Coelestis.SpecialRelativity.FreeParticleLagrangianTest

open Coelestis.SpecialRelativity

/-- The velocity `(3/5, 0, 0)` in units with `c = 1`. -/
private noncomputable def u35 : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • EuclideanSpace.single 0 1

private theorem norm_u35 : ‖u35‖ = 3 / 5 := by
  rw [u35, norm_smul, EuclideanSpace.single, PiLp.norm_single]; norm_num

private theorem u35_subluminal : ‖u35‖ < 1 := by rw [norm_u35]; norm_num

private theorem lorentzFactor_u35 : lorentzFactor 1 u35 = 5 / 4 := by
  rw [lorentzFactor, LorentzGroup.γ, norm_u35, div_one,
    show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Known answer: `L(0) = -mc²`. -/
example (m c : ℝ) : freeLagrangian m c 0 = -(m * c ^ 2) := by
  simp [freeLagrangian]

/-- Known answer: `L(u⃗) = -4/5` for `m = c = 1`. -/
private theorem freeLagrangian_u35 : freeLagrangian 1 1 u35 = -(4 / 5) := by
  rw [freeLagrangian, norm_u35,
    show (1 : ℝ) - (3 / 5) ^ 2 / 1 ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Known answer: `|∇L(u⃗)| = |p⃗| = 3/4`. -/
example : ‖gradient (freeLagrangian 1 1) u35‖ = 3 / 4 := by
  rw [(hasGradientAt_freeLagrangian one_pos u35_subluminal).gradient, momentum, norm_smul,
    lorentzFactor_u35, norm_u35]
  norm_num

/-- Known answer: the energy function at `u⃗` is `γ m c² = 5/4`. -/
example : fderiv ℝ (freeLagrangian 1 1) u35 u35 - freeLagrangian 1 1 u35 = 5 / 4 := by
  rw [freeLagrangian_energyFunction one_pos u35_subluminal, energy, lorentzFactor_u35]
  norm_num

/-- Known answer: the remainder at `u⃗` is `-4/5 - (-1 + 9/50) = 1/50`, inside `[0, 81/1250]`. -/
example : freeLagrangian 1 1 u35 - (-(1 * 1 ^ 2) + 1 / 2 * ‖u35‖ ^ 2) = 1 / 50 := by
  rw [freeLagrangian_u35, norm_u35]; norm_num

/-- Non-vacuity of the remainder bound at `u⃗`. -/
example : 0 ≤ freeLagrangian 1 1 u35 - (-(1 * 1 ^ 2) + 1 / 2 * ‖u35‖ ^ 2) ∧
    freeLagrangian 1 1 u35 - (-(1 * 1 ^ 2) + 1 / 2 * ‖u35‖ ^ 2) ≤ 1 * ‖u35‖ ^ 4 / (2 * 1 ^ 2) :=
  freeLagrangian_nonrelativistic_bounds zero_le_one one_pos u35_subluminal.le

/-- Non-vacuity of the free-motion statement: the constant curve `t ↦ u⃗` satisfies all its
hypotheses. -/
example (t₀ t₁ : ℝ) : momentum 1 1 u35 = momentum 1 1 u35 ∧ u35 = u35 :=
  freeLagrangian_eulerLagrange_free one_pos one_ne_zero (fun _ => u35) (fun _ => u35_subluminal)
    (fun t => hasDerivAt_const t _) t₀ t₁

end Coelestis.SpecialRelativity.FreeParticleLagrangianTest
