import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# MK-47 · Cahn solute drag: maximum drag force and the critical mobility product

**Theory.** Cahn (1962) interpolated the impurity-drag force on a moving grain boundary between
the low-velocity (linear) and high-velocity (`1/v`) limits as

  `P(v) = α v / (1 + β² v²)`,

with a low-velocity drag coefficient `α > 0` and a constant `β > 0`. The drag is maximal at
`v = 1/β`, with maximum value `α / (2β)`, and this maximiser is unique
(`soluteDrag_le`, `soluteDrag_eq_max_iff`).

With an intrinsic boundary mobility `M > 0`, the driving force needed to move the boundary at
velocity `v` is `F(v) = v / M + P(v)`. This force–velocity relation is strictly increasing on
`v ≥ 0` iff `α M ≤ 8` (`drivingForce_strictMonoOn_iff`). For `α M > 8` it is not monotone and
some driving force is balanced by two different velocities (`drivingForce_multivalued`): the
velocity is a multivalued function of the force and the boundary can jump between a slow
(solute-loaded) and a fast (breakaway) branch.

**Setting and assumptions.** Steady state, one boundary, the drag law is Cahn's interpolation
formula taken as given (not derived from the solute diffusion profile); `α, β, M > 0` are
explicit hypotheses.

**Version.** Cahn's interpolation formula `αv/(1 + β²v²)` with an additive intrinsic drag `v/M`.

**Not covered.** The derivation of `α` and `β` from the solute–boundary interaction energy and
the transboundary diffusivity, Lücke–Detert and Lücke–Stüwe models, the exact (non-interpolated)
Cahn drag integral, hysteresis dynamics and stability of the branches, and the solute-dependence
of the critical temperature.

**Proof sketch.** `1 + β²v² − 2βv = (βv − 1)²`. For the monotonicity criterion, with `a = βv₀`,
`b = βv₁`, the sign of `F(v₁) − F(v₀)` is that of `(1 + a²)(1 + b²) + α M (1 − ab)`, and
`(1 + a²)(1 + b²) + 8 (1 − ab) = (ab − 3)² + (a − b)²`. For `α M > 8` take `a = √3` and
`b = √3 + (α M − 8)/4`; the intermediate value theorem then gives a second velocity.

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Cahn's solute-drag force `P(v) = α v / (1 + β² v²)`. -/
noncomputable def soluteDrag (α β v : ℝ) : ℝ := α * v / (1 + β ^ 2 * v ^ 2)

/-- Driving force `F(v) = v / M + P(v)` that moves a boundary of intrinsic mobility `M` at
velocity `v` against solute drag. -/
noncomputable def drivingForce (M α β v : ℝ) : ℝ := v / M + soluteDrag α β v

/-- The solute drag never exceeds `α / (2β)`. -/
theorem soluteDrag_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (v : ℝ) :
    soluteDrag α β v ≤ α / (2 * β) := by
  sorry

/-- The maximum `α / (2β)` is attained at `v = 1/β`. -/
theorem soluteDrag_inv {α β : ℝ} (hβ : 0 < β) : soluteDrag α β (1 / β) = α / (2 * β) := by
  sorry

/-- **Unique maximiser.** For `α > 0` the drag equals its maximum `α / (2β)` only at `v = 1/β`. -/
theorem soluteDrag_eq_max_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (v : ℝ) :
    soluteDrag α β v = α / (2 * β) ↔ v = 1 / β := by
  sorry

/-- `1/β` maximises the drag over all velocities. -/
theorem soluteDrag_isMaxOn {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    IsMaxOn (soluteDrag α β) Set.univ (1 / β) := by
  sorry

/-- **Critical mobility product.** The force–velocity relation `F(v) = v/M + P(v)` is strictly
increasing on `v ≥ 0` iff `α M ≤ 8`. -/
theorem drivingForce_strictMonoOn_iff {M α β : ℝ} (hM : 0 < M) (hα : 0 ≤ α) (hβ : 0 < β) :
    StrictMonoOn (drivingForce M α β) (Set.Ici 0) ↔ α * M ≤ 8 := by
  sorry

/-- **Multivalued velocity.** For `α M > 8` some driving force `F` is balanced by two different
positive velocities. -/
theorem drivingForce_multivalued {M α β : ℝ} (hM : 0 < M) (hα : 0 ≤ α) (hβ : 0 < β)
    (hcrit : 8 < α * M) :
    ∃ F v₀ v₂ : ℝ, 0 < v₀ ∧ v₀ < v₂ ∧ drivingForce M α β v₀ = F ∧ drivingForce M α β v₂ = F := by
  sorry

end Coelestis.Microstructure
