import Coelestis.Nonequilibrium.FokkerPlanck
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for NE-03 · Fokker–Planck equation: the Gibbs density is stationary

1. **The hypotheses can hold together**: the harmonic potential `U(x) = x²/2` at `β = 1` is `C²`,
   its Gibbs density `exp(−x²/2)` is `C²`, has zero current at `x₀ = 0`, and is stationary, so
   every hypothesis of the uniqueness theorem is met by a genuine density. The same holds on `ℝ³`
   for `U(r) = ‖r‖²/2`.
2. **Known answer**: for a free particle (`U = 0`) the Gibbs density is the constant `1`.
3. **Known answer**: for `U = 0` and `β = 1` the linear profile `ρ(x) = x` is stationary
   (`L*ρ = 0`) but carries the constant current `J = −1`; it is not a multiple of the Gibbs
   density, which shows that the zero-flux hypothesis cannot be dropped.
4. **Known answer**: for the harmonic potential `U = x²/2` at `β = 1` the partition function is
   `Z = ∫ exp(−x²/2) dx = √(2π)`, so the normalized stationary density is the standard normal.
-/

namespace Coelestis.Nonequilibrium.Test

open Real MeasureTheory

private lemma harmonic_contDiff : ContDiff ℝ 2 (fun x : ℝ => x ^ 2 / 2) := by fun_prop

private lemma harmonic_gibbs_contDiff : ContDiff ℝ 2 (gibbsDensity 1 (fun x : ℝ => x ^ 2 / 2)) := by
  unfold gibbsDensity; fun_prop

/-- Test 1a: the hypotheses of the uniqueness theorem hold together for `U = x²/2`, `β = 1`,
`ρ = exp(−x²/2)`, `x₀ = 0`. -/
example :
    (1 : ℝ) ≠ 0 ∧ ContDiff ℝ 2 (fun x : ℝ => x ^ 2 / 2) ∧
      ContDiff ℝ 2 (gibbsDensity 1 (fun x : ℝ => x ^ 2 / 2)) ∧
      (∀ x, fokkerPlanckOp 1 (fun x : ℝ => x ^ 2 / 2) (gibbsDensity 1 (fun x : ℝ => x ^ 2 / 2)) x
        = 0) ∧
      smoluchowskiCurrent 1 (fun x : ℝ => x ^ 2 / 2) (gibbsDensity 1 (fun x : ℝ => x ^ 2 / 2)) 0
        = 0 :=
  ⟨one_ne_zero, harmonic_contDiff, harmonic_gibbs_contDiff,
    fokkerPlanckOp_gibbs_eq_zero one_ne_zero (harmonic_contDiff.differentiable (by norm_num)),
    smoluchowskiCurrent_gibbs_eq_zero one_ne_zero
      (harmonic_contDiff.differentiable (by norm_num)) 0⟩

/-- Test 1b: on `ℝ³` the harmonic potential `‖r‖²/2` is differentiable, so its Gibbs density is
stationary for the three-dimensional operator. -/
example (r : EuclideanSpace ℝ (Fin 3)) :
    fokkerPlanckOpEuclid 1 (fun s : EuclideanSpace ℝ (Fin 3) => ‖s‖ ^ 2 / 2)
      (gibbsDensityEuclid 1 (fun s => ‖s‖ ^ 2 / 2)) r = 0 := by
  have hU : Differentiable ℝ (fun s : EuclideanSpace ℝ (Fin 3) => ‖s‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := 1)).differentiable (by norm_num)
  refine fokkerPlanckOpEuclid_gibbs_eq_zero one_ne_zero ?_ r
  have h2 := hU.mul_const (2 : ℝ)⁻¹
  simp only [← div_eq_mul_inv] at h2
  exact h2

/-- Test 2: for a free particle the Gibbs density is the constant `1`. -/
example (β x : ℝ) : gibbsDensity β (fun _ => 0) x = 1 := by
  simp [gibbsDensity]

/-- Test 3a: for `U = 0`, `β = 1`, the linear profile `ρ(x) = x` is stationary. -/
example (x : ℝ) : fokkerPlanckOp 1 (fun _ => 0) (fun y => y) x = 0 := by
  simp [fokkerPlanckOp]

/-- Test 3b: but it carries the constant current `−1`, so zero flux fails. -/
example (x : ℝ) : smoluchowskiCurrent 1 (fun _ => 0) (fun y => y) x = -1 := by
  simp [smoluchowskiCurrent]

/-- Test 4: the harmonic partition function is `√(2π)`. -/
example : ∫ x, gibbsDensity 1 (fun x : ℝ => x ^ 2 / 2) x = Real.sqrt (2 * π) := by
  have h := integral_gaussian (1 / 2)
  have hfun : (fun x : ℝ => gibbsDensity 1 (fun x : ℝ => x ^ 2 / 2) x) =
      fun x => Real.exp (-(1 / 2) * x ^ 2) := by
    funext x; simp only [gibbsDensity]; congr 1; ring
  rw [hfun, h]
  congr 1; field_simp

end Coelestis.Nonequilibrium.Test
