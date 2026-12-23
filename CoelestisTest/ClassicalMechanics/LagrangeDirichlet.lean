import Coelestis.ClassicalMechanics.LagrangeDirichlet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# CM-09 · Tests for the Lagrange–Dirichlet stability theorem

1. **The hypotheses can hold together** (the statements are not vacuous): the harmonic potential
   `U(x) = ½|x|²` on `ℝ¹` is differentiable with gradient `∇U(x) = x` and a strict local minimum at
   `0`, and the oscillation `q(t) = cos t · e₀`, `p(t) = −sin t · e₀` with `m = 1` solves Newton's
   equation. The theorem therefore applies to it.
2. **Known answers**: along that oscillation the energy is `½` at every time, as conservation
   predicts (`cos² t + sin² t = 1`); and from the definition,
   `H(0, 4 e₀) = 4² / (2 · 2) = 4` for `m = 2`, `U = 0`.
-/

namespace Coelestis.ClassicalMechanics.LagrangeDirichletTest

open Coelestis.ClassicalMechanics
open scoped InnerProductSpace Topology

private noncomputable def e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private noncomputable def Uharm (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖x‖ ^ 2 / 2

private theorem e₀_norm : ‖e₀‖ = 1 := by simp [e₀]

private theorem Uharm_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) : HasGradientAt Uharm x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have := HasFDerivAt.mul_const (hasStrictFDerivAt_norm_sq x).hasFDerivAt (1 / 2 : ℝ)
  convert this using 1
  · funext y; rw [Uharm, div_eq_mul_one_div]
  · ext y
    simp [InnerProductSpace.toDual_apply_apply]

private theorem Uharm_differentiable : Differentiable ℝ Uharm := fun x =>
  (Uharm_hasGradientAt x).differentiableAt

private theorem Uharm_gradient (x : EuclideanSpace ℝ (Fin 1)) : gradient Uharm x = x :=
  (Uharm_hasGradientAt x).gradient

private theorem Uharm_strictMin : ∀ᶠ x in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1)), Uharm 0 < Uharm x := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp only [Uharm, norm_zero]
  norm_num
  positivity

/-- Test 1: the harmonic oscillation solves Newton's equation with `m = 1`, `U = ½|x|²`. -/
private theorem oscillation_isNewtonSolution :
    IsNewtonSolution 1 Uharm (fun t => Real.cos t • e₀) (fun t => (-Real.sin t) • e₀) := by
  intro t
  refine ⟨?_, ?_⟩
  · simpa using (Real.hasDerivAt_cos t).smul_const e₀
  · rw [Uharm_gradient, ← neg_smul]
    simpa using ((Real.hasDerivAt_sin t).neg).smul_const e₀

/-- Test 1 (cont.): the Lagrange–Dirichlet theorem applies to this system. -/
example : ∀ ε > 0, ∃ δ > 0, ∀ q p : ℝ → EuclideanSpace ℝ (Fin 1), IsNewtonSolution 1 Uharm q p →
    ‖q 0 - 0‖ + ‖p 0‖ < δ → ∀ t, 0 ≤ t → ‖q t - 0‖ + ‖p t‖ < ε :=
  lagrangeDirichlet_stable one_pos Uharm_differentiable Uharm_strictMin

/-- Test 2a: the energy of the oscillation is `½` at every time. -/
example (t : ℝ) : mechanicalEnergy 1 Uharm (Real.cos t • e₀) ((-Real.sin t) • e₀) = 1 / 2 := by
  simp only [mechanicalEnergy, Uharm, norm_smul, e₀_norm, Real.norm_eq_abs, abs_neg, mul_one,
    sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Test 2a (cont.): conservation gives the same value as at `t = 0`. -/
example (t : ℝ) :
    mechanicalEnergy 1 Uharm (Real.cos t • e₀) ((-Real.sin t) • e₀) =
      mechanicalEnergy 1 Uharm (Real.cos 0 • e₀) ((-Real.sin 0) • e₀) :=
  mechanicalEnergy_conserved (q := fun t => Real.cos t • e₀) (p := fun t => (-Real.sin t) • e₀)
    Uharm_differentiable oscillation_isNewtonSolution t

/-- Test 2b: `H(0, 4 e₀) = 4² / (2 · 2) = 4` for `m = 2`, `U = 0`. -/
example : mechanicalEnergy 2 (fun _ => 0) 0 ((4 : ℝ) • e₀) = 4 := by
  simp only [mechanicalEnergy, norm_smul, e₀_norm, Real.norm_eq_abs]
  norm_num

end Coelestis.ClassicalMechanics.LagrangeDirichletTest
