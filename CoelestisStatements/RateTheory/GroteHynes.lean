import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# RT-11 · Grote–Hynes transmission at a parabolic barrier

The linearized classical generalized Langevin model takes a positive barrier angular frequency
`ωBarrier` and the real-axis Laplace transform `friction` of the mass-normalized memory kernel.
The positive unstable-mode frequency `λ` solves `λ (λ + friction λ) = ωBarrier²`. The
parabolic-barrier Grote–Hynes rate model multiplies the TST rate by `λ / ωBarrier`.

For existence and uniqueness, assume the transform is finite and nonnegative on `[0, ∞)`,
and that `s * friction s` is continuous and nondecreasing there. Adding `s²` gives a
strictly increasing characteristic function that brackets `ωBarrier²` on `[0, ωBarrier]`.
The characteristic equation gives equivalent expressions for transmission and bounds the
resulting rate. The model takes the transform and the parabolic-barrier rate law as inputs.
-/

namespace Coelestis.RateTheory

open Set

/-- The transmission multiplier defined by the reactive-to-bare barrier frequency ratio. -/
noncomputable def groteHynesTransmission (ωBarrier reactive : ℝ) : ℝ :=
  reactive / ωBarrier

/-- The classical Grote–Hynes rate in the parabolic-barrier model. -/
noncomputable def groteHynesRate (ωBarrier reactive tstRate : ℝ) : ℝ :=
  groteHynesTransmission ωBarrier reactive * tstRate

/-- The self-consistent frequency equation has a unique positive solution. -/
theorem groteHynesReactiveFrequency_existsUnique (ωBarrier : ℝ) (friction : ℝ → ℝ)
    (hBarrier : 0 < ωBarrier)
    (hFriction : ∀ s ≥ 0, 0 ≤ friction s)
    (hContinuous : ContinuousOn (fun s => s * friction s) (Ici 0))
    (hMonotone : MonotoneOn (fun s => s * friction s) (Ici 0)) :
    ∃! reactive : ℝ, 0 < reactive ∧
      reactive = ωBarrier ^ 2 / (reactive + friction reactive) := by
  sorry

/-- At the growing mode, transmission is the barrier frequency divided by the sum of the
reactive frequency and the transformed friction. It lies in `(0, 1]`. -/
theorem groteHynesTransmission_eq_and_bounds (ωBarrier reactive : ℝ) (friction : ℝ → ℝ)
    (hBarrier : 0 < ωBarrier) (hGrowing : 0 < reactive) (hFriction : 0 ≤ friction reactive)
    (hFrequency : reactive = ωBarrier ^ 2 / (reactive + friction reactive)) :
    groteHynesTransmission ωBarrier reactive = ωBarrier / (reactive + friction reactive) ∧
      0 < groteHynesTransmission ωBarrier reactive ∧
      groteHynesTransmission ωBarrier reactive ≤ 1 := by
  sorry

/-- The modeled rate is positive and bounded above by the positive TST rate. -/
theorem groteHynesRate_bounds (ωBarrier reactive tstRate : ℝ) (friction : ℝ → ℝ)
    (hBarrier : 0 < ωBarrier) (hGrowing : 0 < reactive) (hFriction : 0 ≤ friction reactive)
    (hFrequency : reactive = ωBarrier ^ 2 / (reactive + friction reactive))
    (hTST : 0 < tstRate) :
    0 < groteHynesRate ωBarrier reactive tstRate ∧
      groteHynesRate ωBarrier reactive tstRate ≤ tstRate := by
  sorry

end Coelestis.RateTheory
