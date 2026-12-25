import Coelestis.VibrationRotation.WatsonQuantumOrdering
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Tests for VR-13 · Watson's quantum ordering

1. **Schrödinger model (non-vacuity).** One normal coordinate. Functions are complex polynomials
   in `Q`, acting on the polynomials by left multiplication (`Algebra.lmul`), and
   `P = −iħ d/dQ`. Then `[P, f] = −iħ f'` for every polynomial `f`, and the angular momenta
   `J_a = 0` commute with all functions. So the hypotheses `hJ`, `hP` of
   `darlingDennison_eq_watsonOrdered` hold with `∂ = d/dQ`, and the theorem applies, here with
   the constant weight `s = 2`.
2. **Known answer: canonical commutator.** In that model `[P, Q] = −iħ`.
3. **Known answer: ordering potential of a constant weight.** For `s = 2` (derivatives zero) and
   `ζ = 0`, the ordering potential vanishes.
-/

namespace Coelestis.VibrationRotation.WatsonQuantumTest

open Polynomial Coelestis.VibrationRotation

/-- Multiplication operators on `ℂ[Q]`. -/
noncomputable abbrev mulOp : ℂ[X] →ₐ[ℂ] Module.End ℂ ℂ[X] := Algebra.lmul ℂ ℂ[X]

/-- The momentum `P = −iħ d/dQ` on `ℂ[Q]`. -/
noncomputable def momentum (ħ : ℝ) : Module.End ℂ ℂ[X] :=
  (-(Complex.I * ħ)) • (derivative : ℂ[X] →ₗ[ℂ] ℂ[X])

theorem momentum_commutator (ħ : ℝ) (f : ℂ[X]) :
    momentum ħ * mulOp f - mulOp f * momentum ħ = (-(Complex.I * ħ)) • mulOp (derivative f) := by
  refine LinearMap.ext fun g => ?_
  simp only [momentum, mulOp, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', derivative_mul, smul_eq_C_mul]
  ring

/-- Known answer: `[P, Q] = −iħ` on `ℂ[Q]`. -/
theorem canonical_commutator (ħ : ℝ) :
    momentum ħ * mulOp X - mulOp X * momentum ħ = (-(Complex.I * ħ)) • (1 : Module.End ℂ ℂ[X]) := by
  rw [momentum_commutator, derivative_X, map_one]

/-- Known answer: a constant weight leaves no ordering potential. -/
theorem orderingPotential_const (ħ : ℝ) (μ : Fin 3 → Fin 3 → ℂ[X]) :
    orderingPotential ħ (fun _ _ _ => (0 : ℂ)) (fun _ : Fin 1 => (X : ℂ[X]))
      (fun _ => derivative) μ (C 2) (C (1 / 2)) = 0 := by
  simp [orderingPotential, coriolisDerivation]

/-- Non-vacuity: the hypotheses of `darlingDennison_eq_watsonOrdered` hold together in the
Schrödinger model with one mode, any symmetric `μ`, and the invertible weight `s = 2`. -/
example (ħ : ℝ) (ζ : Fin 3 → Fin 1 → Fin 1 → ℂ) (μ : Fin 3 → Fin 3 → ℂ[X])
    (hSymm : ∀ a b, μ a b = μ b a) (V : ℂ[X]) :
    (1 / 2 : ℂ) • ∑ a, ∑ b, mulOp (C 2) * ((0 : Fin 3 → Module.End ℂ ℂ[X]) a -
        quantumVibAngMom mulOp ζ (fun _ => X) (fun _ => momentum ħ) a) *
        mulOp (μ a b * C (1 / 2) ^ 2) * ((0 : Fin 3 → Module.End ℂ ℂ[X]) b -
        quantumVibAngMom mulOp ζ (fun _ => X) (fun _ => momentum ħ) b) * mulOp (C 2) +
      (1 / 2 : ℂ) • ∑ _k : Fin 1, mulOp (C 2) * momentum ħ * mulOp (C (1 / 2) ^ 2) *
        momentum ħ * mulOp (C 2) + mulOp V =
    (1 / 2 : ℂ) • ∑ a, ∑ b, ((0 : Fin 3 → Module.End ℂ ℂ[X]) a -
        quantumVibAngMom mulOp ζ (fun _ => X) (fun _ => momentum ħ) a) * mulOp (μ a b) *
        ((0 : Fin 3 → Module.End ℂ ℂ[X]) b -
        quantumVibAngMom mulOp ζ (fun _ => X) (fun _ => momentum ħ) b) +
      (1 / 2 : ℂ) • ∑ _k : Fin 1, momentum ħ * momentum ħ +
      mulOp (orderingPotential ħ ζ (fun _ => X) (fun _ => derivative) μ (C 2) (C (1 / 2))) +
      mulOp V :=
  darlingDennison_eq_watsonOrdered mulOp ħ 0 (fun _ => momentum ħ) (fun _ => X) ζ
    (fun _ => derivative) μ (C 2) (C (1 / 2)) V (fun _ _ => by simp)
    (fun _ f => momentum_commutator ħ f) hSymm
    (by rw [← C_mul]; norm_num)

end Coelestis.VibrationRotation.WatsonQuantumTest
