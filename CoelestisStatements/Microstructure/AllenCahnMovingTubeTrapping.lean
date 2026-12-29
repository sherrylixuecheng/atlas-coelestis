import CoelestisStatements.Microstructure.AllenCahnMovingDistanceBarrier
import Mathlib.Tactic

/-!
# MK-14 · Local zero-set trapping in a moving Allen–Cahn tube

Let a classical Allen–Cahn solution be ordered between the shifted standing
waves on the initial slice and both lateral tube levels. The prescribed
distance is continuous, with classical derivatives, the eikonal identity and
an absolute heat-residual bound `M` in the strict tube. Parabolic comparison
propagates the two barriers through the final time. Every zero of the actual
solution in the tube then satisfies `|d(t,x)| ≤ η + M t`. The result supplies
one-sided confinement in signed-distance value on the given tube. It uses
supplied boundary ordering and distance regularity. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set InnerProductSpace
open scoped Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A classical solution with ordered initial and lateral values stays
between the shifted waves. Its zero set lies in the stated distance band. -/
theorem allenCahn_moving_tube_zero_trapping (d u : ℝ × E → ℝ) (T r R ε η M : ℝ)
    (hε : 0 < ε) (hd : Continuous d)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |d (t, x)| ≤ r → ‖x‖ ≤ R)
    (hu : ContinuousOn u {p | p.1 ∈ Icc (0 : ℝ) T ∧ |d p| ≤ r})
    (hdTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ d (s, x)) t)
    (hdSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ d (t, y)) x)
    (huTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (huSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x)
    (hEikonal : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      ‖gradient (fun y ↦ d (t, y)) x‖ ^ 2 = 1)
    (hError : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      |deriv (fun s ↦ d (s, x)) t - (Δ (fun y ↦ d (t, y))) x| ≤ M)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |d (t, x)| < r →
      allenCahnProfileResidual ε u (t, x) = 0)
    (hInitial : ∀ x, |d (0, x)| ≤ r →
      allenCahnWave ε (d (0, x) - η) ≤ u (0, x) ∧
        u (0, x) ≤ allenCahnWave ε (d (0, x) + η))
    (hLateral : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |d (t, x)| = r →
      allenCahnWave ε (d (t, x) - (η + M * t)) ≤ u (t, x) ∧
        u (t, x) ≤ allenCahnWave ε (d (t, x) + (η + M * t))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |d (t, x)| ≤ r →
      allenCahnWave ε (d (t, x) - (η + M * t)) ≤ u (t, x) ∧
        u (t, x) ≤ allenCahnWave ε (d (t, x) + (η + M * t)) ∧
        (u (t, x) = 0 → |d (t, x)| ≤ η + M * t) := by
  sorry

end Coelestis.Microstructure
