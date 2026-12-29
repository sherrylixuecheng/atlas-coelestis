import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CD-39 · Local gap edge in the repulsive delta-comb model

For the dimensionless wave number x = ka and positive delta-barrier strength P,
use the reduced Kronig–Penney discriminant cos x + P sin x / x. The band
condition is |discriminant| ≤ 1. At x = π the discriminant is −1 and has
strictly negative derivative, giving a band arbitrarily close on the left and
a forbidden interval on the right. The transfer law itself is outside this
module; every gap edge `x = nπ` and the upper edge of each gap are in the
appended CD-39 restore section.
-/

namespace Coelestis.CondensedMatter

open Filter Topology

/-- Half the transfer trace for the reduced delta-comb band condition. -/
noncomputable def deltaCombDiscriminant (P x : ℝ) : ℝ :=
  Real.cos x + P * (Real.sin x / x)

/-- A repulsive comb has an allowed interval immediately below π and a gap above π. -/
theorem delta_comb_first_gap_edge {P : ℝ} (hP : 0 < P) :
    deltaCombDiscriminant P Real.pi = -1 ∧
    (∀ᶠ x in 𝓝[<] Real.pi, |deltaCombDiscriminant P x| < 1) ∧
    (∀ᶠ x in 𝓝[>] Real.pi, 1 < |deltaCombDiscriminant P x|) := by
  sorry

/-! ### CD-39 restore (appended 2026-12-25, Claude Opus 5.5 medium): every gap edge

For `n ≥ 1` the discriminant equals `(-1)ⁿ` at `x = nπ`, the band reaches `nπ` from the left,
and on `(nπ, (n+1)π)` there is a single upper edge `b`: the gap is exactly `(nπ, b)` and the
whole interval `(b, (n+1)π)` is allowed. Writing `x = nπ + t`, the discriminant is
`(-1)ⁿ (cos t + P sin t/(nπ+t))` and `cos t + P sin t/(nπ+t) - 1 = 2 sin(t/2) h(t)` with
`h(t) = P cos(t/2)/(nπ+t) - sin(t/2)` strictly decreasing from `P/(nπ) > 0` to `-1`.
-/

/-- Every gap of the repulsive delta comb: for `n ≥ 1` the discriminant is `(-1)ⁿ` at `nπ`, the
band condition holds immediately to the left of `nπ`, and there is an upper gap edge
`b ∈ (nπ, (n+1)π)` with discriminant `(-1)ⁿ` such that `(nπ, b)` is forbidden and
`(b, (n+1)π)` is allowed. -/
theorem delta_comb_gap_edges {P : ℝ} (hP : 0 < P) (n : ℕ) (hn : 0 < n) :
    deltaCombDiscriminant P (n * Real.pi) = (-1) ^ n ∧
    (∀ᶠ x in 𝓝[<] ((n : ℝ) * Real.pi), |deltaCombDiscriminant P x| < 1) ∧
    ∃ b : ℝ, (n : ℝ) * Real.pi < b ∧ b < ((n : ℝ) + 1) * Real.pi ∧
      deltaCombDiscriminant P b = (-1) ^ n ∧
      (∀ x ∈ Set.Ioo ((n : ℝ) * Real.pi) b, 1 < |deltaCombDiscriminant P x|) ∧
      (∀ x ∈ Set.Ioo b (((n : ℝ) + 1) * Real.pi), |deltaCombDiscriminant P x| < 1) := by
  sorry

end Coelestis.CondensedMatter
