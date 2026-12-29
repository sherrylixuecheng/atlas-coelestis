import Coelestis.SoftMatter.FrankSaddleSplayCompactVariation

/-!
# A nonzero local saddle-splay density with zero integral

A smooth cutoff times the identity field agrees with the zero field outside
a compact ball. Its Cartesian gradient at the origin is the identity,
giving saddle-splay density 6 there, while its total saddle-splay integral
vanishes on a larger ball.
-/

set_option autoImplicit false
open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Coelestis.SoftMatter

example :
    let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let n : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => b x • x
    frankSaddleDensity (frankDirectorGradient n 0) = 6 ∧
      (∫ x in Metric.ball (0 : Fin 3 → ℝ) 3,
        frankSaddleDensity (frankDirectorGradient n x)) = 0 := by
  let b : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let n : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => b x • x
  change frankSaddleDensity (frankDirectorGradient n 0) = 6 ∧ _
  have hNear : n =ᶠ[𝓝 0] (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) := by
    filter_upwards [b.eventuallyEq_one] with x hx
    change b x = 1 at hx
    simp [n, hx]
  have hGrad : frankDirectorGradient n 0 = 1 := by
    ext i j
    have hComp : (fun x => n x i) =ᶠ[𝓝 0] fun x => x i :=
      hNear.mono fun _ hx => congrFun hx i
    rw [frankDirectorGradient, hComp.fderiv_eq, fderiv_apply differentiableAt_id i, fderiv_fun_id]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hCompact : IsCompact (Metric.closedBall (0 : Fin 3 → ℝ) 2) :=
    isCompact_closedBall _ _
  have hAgree : EqOn n (fun _ => 0) (Metric.closedBall (0 : Fin 3 → ℝ) 2)ᶜ := by
    intro x hx
    have hDist : (2 : ℝ) ≤ dist x (0 : Fin 3 → ℝ) :=
      (not_le.mp (show ¬ dist x (0 : Fin 3 → ℝ) ≤ 2 from hx)).le
    have hb : b x = 0 := b.zero_of_le_dist hDist
    simp [n, hb]
  refine ⟨?_, ?_⟩
  · rw [hGrad]
    norm_num [frankSaddleDensity, Matrix.trace_one]
  · have hZero (x : Fin 3 → ℝ) :
        frankDirectorGradient (fun _ => (0 : Fin 3 → ℝ)) x = 0 := by
      ext i j
      simp [frankDirectorGradient, fderiv_const]
    change (∫ x in Metric.ball (0 : Fin 3 → ℝ) 3,
      frankSaddleDensity (frankDirectorGradient n x)) = 0
    simpa [hZero, frankSaddleDensity] using
      frank_saddleSplay_compactVariation (Metric.ball (0 : Fin 3 → ℝ) 3)
        (Metric.closedBall (0 : Fin 3 → ℝ) 2) hCompact
        (Metric.closedBall_subset_ball (by norm_num)) n (fun _ => 0)
        (b.contDiff.smul contDiff_id) contDiff_const hAgree

end Coelestis.SoftMatter
