import CoelestisStatements.DefectsDiffusion.FisherFrozenLeakage

/-!
# DD-09 · Wall concentration and flux for a smooth Fisher inlet history

Superpose the half-space step profiles for a wall history with continuous
derivative, keeping the possible initial step C(0). The elapsed-time
substitution s = t − y² removes the inverse-square-root singularity in the
wall gradient. The superposition attains the prescribed wall concentration
and its exact wall flux contains the Abel history term in the regular
y coordinate. The wall history is prescribed in this result. Solving the
coupled longitudinal evolution with this flux requires further work.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open Set Filter MeasureTheory
open scoped Topology

/-- The step superposition after the square-root elapsed-time substitution. -/
noncomputable def fisherSmoothBulk (D t : ℝ) (C q : ℝ → ℝ) (x : ℝ) : ℝ :=
  fisherFrozenBulk D t (C 0) x +
    ∫ y in (0 : ℝ)..Real.sqrt t, (2 * y * q (t - y ^ 2)) * fisherFrozenBulk D (y ^ 2) 1 x
/-- The smooth-history construction attains the prescribed wall concentration. -/
theorem fisher_smooth_history_wall (D t : ℝ) (C q : ℝ → ℝ) (ht : 0 < t)
    (hq : Continuous q) (hC : ∀ s, HasDerivAt C (q s) s) :
    fisherSmoothBulk D t C q 0 = C t := by
  sorry

/-- The outward Fick flux retains the smooth wall history in an ordinary integral. -/
theorem fisher_smooth_history_flux (D t : ℝ) (C q : ℝ → ℝ) (hD : 0 < D) (ht : 0 < t)
    (hq : Continuous q) :
    -D * deriv (fisherSmoothBulk D t C q) 0 =
      D * C 0 / (Real.sqrt Real.pi * Real.sqrt (D * t)) +
      (2 * D / (Real.sqrt Real.pi * Real.sqrt D)) *
        (∫ y in (0 : ℝ)..Real.sqrt t, q (t - y ^ 2)) := by
  sorry

end Coelestis.DefectsDiffusion
