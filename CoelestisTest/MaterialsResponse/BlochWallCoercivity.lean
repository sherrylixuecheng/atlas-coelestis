import Coelestis.MaterialsResponse.BlochWallCoercivity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# MR-22 · A nonzero orthogonal compact Bloch-wall variation

Multiply the real coordinate by a centered smooth bump. The result is
odd, equals one at x=1, and is orthogonal to the even speed of the
centered unit wall. Its linearized square obeys the whole-line estimate.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.MaterialsResponse

private noncomputable def unitWall (x : ℝ) : ℝ := 2 * Real.arctan (Real.exp x)

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private noncomputable def oddVariation (x : ℝ) : ℝ := x * unitBump x

private lemma unitWall_deriv : deriv unitWall = fun x => Real.sin (unitWall x) := by
  funext x
  have h := (blochWall_minimizer 1 1 one_pos one_pos).2.2.1 x
  change deriv (fun y : ℝ => 2 * Real.arctan (Real.exp y)) x =
    Real.sin (2 * Real.arctan (Real.exp x))
  simpa only [div_self one_ne_zero, one_mul] using h.deriv

private lemma unitWall_deriv_even (x : ℝ) : deriv unitWall (-x) = deriv unitWall x := by
  rw [unitWall_deriv]
  change Real.sin (2 * Real.arctan (Real.exp (-x))) = Real.sin (2 * Real.arctan (Real.exp x))
  rw [Real.exp_neg, Real.arctan_inv_of_pos (Real.exp_pos x),
    show 2 * (Real.pi / 2 - Real.arctan (Real.exp x)) =
      Real.pi - 2 * Real.arctan (Real.exp x) by ring, Real.sin_pi_sub]

example : oddVariation 1 = 1 ∧ (∫ x, oddVariation x * deriv unitWall x) = 0 ∧
    (∫ x, oddVariation x ^ 2) ≤
      ∫ x, (deriv oddVariation x - Real.cos (unitWall x) * oddVariation x) ^ 2 := by
  have hcont : ContDiff ℝ 1 oddVariation := contDiff_id.mul unitBump.contDiff
  have hs : HasCompactSupport oddVariation := unitBump.hasCompactSupport.mul_left (f := id)
  have hθ : unitWall = fun x => 2 * Real.arctan (Real.exp ((1 : ℝ) / 1 * (x - 0))) := by
    funext x
    simp [unitWall]
  have hd (x : ℝ) : HasDerivAt oddVariation (deriv oddVariation x) x :=
    (hcont.differentiable one_ne_zero x).hasDerivAt
  have hv : Continuous (deriv oddVariation) := hcont.continuous_deriv_one
  let f (x : ℝ) := oddVariation x * deriv unitWall x
  have hfOdd (x : ℝ) : f (-x) = -f x := by
    dsimp only [f, oddVariation]
    rw [unitBump.neg, unitWall_deriv_even]
    ring
  have hOrth : ∫ x, f x = 0 := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      measurableEmbedding_neg f
    have hh : (∫ x, f (-x)) = ∫ x, -f x :=
      integral_congr_ae (ae_of_all _ hfOdd)
    rw [hh, integral_neg] at h
    linarith
  refine ⟨?_, hOrth, ?_⟩
  · have hB : unitBump 1 = 1 := by
      apply unitBump.one_of_mem_closedBall
      norm_num [unitBump, Metric.mem_closedBall, Real.dist_eq]
    simp [oddVariation, hB]
  · simpa only [one_pow, one_mul] using
      blochWall_coercive_orthogonal_compact unitWall oddVariation (deriv oddVariation)
        1 1 0 one_pos one_pos hθ hd hv hs hOrth

end Coelestis.MaterialsResponse
