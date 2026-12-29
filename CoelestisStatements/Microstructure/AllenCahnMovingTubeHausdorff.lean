import CoelestisStatements.Microstructure.AllenCahnMovingTubeTrapping
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# MK-59 · Two-sided zero-set approximation in a moving Allen–Cahn tube

The ordered standing waves from MK-58 give opposite weak signs at the two
ends of a normal segment of half-length `η + M t`. Continuity supplies a zero
on each such segment. For a nonempty reference interface whose supplied
distance agrees in absolute value with metric distance, this combines with
the forward trapping bound to control the Hausdorff distance to the zeros
inside the tube. The distance chart, normal segments and boundary ordering
are hypotheses. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set InnerProductSpace
open scoped Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a unit normal segment with affine signed distance, the lower barrier at the positive
end and the upper barrier at the negative end force a zero at distance at most `a`. -/
theorem allenCahn_zero_on_normal_segment (d u : E → ℝ) (y n : E) (a ε : ℝ)
    (ha : 0 ≤ a) (hn : ‖n‖ = 1)
    (hSegment : ∀ s ∈ Icc (-a) a, d (y + s • n) = s)
    (hu : ContinuousOn u {x | |d x| ≤ a})
    (hLower : allenCahnWave ε (d (y + a • n) - a) ≤ u (y + a • n))
    (hUpper : u (y + (-a) • n) ≤ allenCahnWave ε (d (y + (-a) • n) + a)) :
    ∃ s ∈ Icc (-a) a, u (y + s • n) = 0 ∧ dist y (y + s • n) ≤ a := by
  sorry

variable [FiniteDimensional ℝ E]

/-- With a nonempty reference interface, signed distance and available unit normals, the
comparison barriers give a zero within `η + M t` of each interface point and the same
Hausdorff bound for the set of all solution zeros inside the closed tube at time `t`. -/
theorem allenCahn_moving_tube_zero_hausdorff (d u : ℝ × E → ℝ) (T r R ε η M : ℝ)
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
        u (t, x) ≤ allenCahnWave ε (d (t, x) + (η + M * t)))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (hOffset : 0 ≤ η + M * t) (hWidth : η + M * t ≤ r)
    (hInterface : ({y : E | d (t, y) = 0} : Set E).Nonempty)
    (hDistance : ∀ x : E, |d (t, x)| ≤ r →
      Metric.infDist x {y : E | d (t, y) = 0} = |d (t, x)|)
    (hNormal : ∀ y : E, d (t, y) = 0 → ∃ n : E, ‖n‖ = 1 ∧
      ∀ s ∈ Icc (-(η + M * t)) (η + M * t), d (t, y + s • n) = s) :
    let Z := {x : E | |d (t, x)| ≤ r ∧ u (t, x) = 0}
    let Γ := {y : E | d (t, y) = 0}
    Z.Nonempty ∧ (∀ y ∈ Γ, ∃ x ∈ Z, dist y x ≤ η + M * t) ∧
      Metric.hausdorffDist Z Γ ≤ η + M * t := by
  sorry

end Coelestis.Microstructure
