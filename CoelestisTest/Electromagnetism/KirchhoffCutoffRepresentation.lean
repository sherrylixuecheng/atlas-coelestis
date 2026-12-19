import Coelestis.Electromagnetism.KirchhoffCutoffRepresentation

/-!
# Tests for EL-10 · Kirchhoff–Helmholtz cutoff representation formula

* Known answers: the local definitions agree with EL-58's `coordLaplacian3` and
  `helmholtzGreen3`; the Green function vanishes at the origin by the division convention; the
  Laplacian of a constant is zero.
* Witness: a smooth bump cutoff (`ContDiffBump` cast to `ℂ`, equal to `1` near the centre) and the
  constant solution `u = c` of `Δu = 0` (`k = 0`) satisfy every hypothesis together, and the
  theorem then gives `c = -∫ G₀(x - x₀) c Δχ(x) dx`.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffCutoffRepresentationTest

open MeasureTheory Filter Real Set Coelestis.Electromagnetism
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example : kirchhoffLaplacian3 = coordLaplacian3 := rfl

example (k : ℝ) : kirchhoffGreen3 k = helmholtzGreen3 k := rfl

example (k : ℝ) : kirchhoffGreen3 k 0 = 0 := by simp [kirchhoffGreen3]

theorem laplacian_const (c : ℂ) (x : E3) : kirchhoffLaplacian3 (fun _ => c) x = 0 := by
  simp [kirchhoffLaplacian3]

/-- Witness: a bump cutoff around `x₀` and a constant solution with `k = 0` satisfy all
hypotheses of `kirchhoff_cutoff_representation`. -/
theorem constant_solution_bump (x₀ : E3) (f : ContDiffBump x₀) (c : ℂ) :
    c = -∫ x, kirchhoffGreen3 0 (x - x₀) *
      (2 * kirchhoffGradDot3 (fun y => ((f y : ℝ) : ℂ)) (fun _ => c) x +
        c * kirchhoffLaplacian3 (fun y => ((f y : ℝ) : ℂ)) x) := by
  have hχ : ContDiff ℝ 2 (fun y => ((f y : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp f.contDiff
  have hSupp : HasCompactSupport (fun y => ((f y : ℝ) : ℂ)) :=
    f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hOne : ∀ᶠ x in 𝓝 x₀, ((f x : ℝ) : ℂ) = 1 := by
    filter_upwards [Metric.closedBall_mem_nhds x₀ f.rIn_pos] with x hx
    simp [f.one_of_mem_closedBall hx]
  exact kirchhoff_cutoff_representation 0 (fun _ => c) _ x₀ contDiff_const hχ hSupp
    (fun x _ => by simp [laplacian_const]) hOne

/-- The integrand vanishes near `x₀` for the bump cutoff. -/
example (x₀ : E3) (f : ContDiffBump x₀) (c : ℂ) :
    ∀ᶠ x in 𝓝 x₀, 2 * kirchhoffGradDot3 (fun y => ((f y : ℝ) : ℂ)) (fun _ => c) x +
      c * kirchhoffLaplacian3 (fun y => ((f y : ℝ) : ℂ)) x = 0 := by
  refine kirchhoff_cutoff_integrand_eventually_zero (fun _ => c) _ x₀ ?_
  filter_upwards [Metric.closedBall_mem_nhds x₀ f.rIn_pos] with x hx
  simp [f.one_of_mem_closedBall hx]

/-- A concrete bump exists, so the witness is not vacuous. -/
example (x₀ : E3) : Nonempty (ContDiffBump x₀) := ⟨⟨1, 2, one_pos, one_lt_two⟩⟩

end Coelestis.Electromagnetism.KirchhoffCutoffRepresentationTest
