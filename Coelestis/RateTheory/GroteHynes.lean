import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  let characteristic : ℝ → ℝ := fun s => s ^ 2 + s * friction s
  have hIncreasing : StrictMonoOn characteristic (Ici 0) := by
    intro x hx y hy hxy
    have hSquare : x ^ 2 < y ^ 2 := by
      simpa only [pow_two] using mul_self_lt_mul_self (show 0 ≤ x from hx) hxy
    exact add_lt_add_of_lt_of_le hSquare (hMonotone hx hy hxy.le)
  have hCont : ContinuousOn characteristic (Icc 0 ωBarrier) :=
    (continuous_id.pow 2).continuousOn.add (hContinuous.mono fun _ hs => hs.1)
  have hBracket : ωBarrier ^ 2 ∈ Icc (characteristic 0) (characteristic ωBarrier) := by
    constructor
    · simpa [characteristic] using sq_nonneg ωBarrier
    · exact le_add_of_nonneg_right (mul_nonneg hBarrier.le (hFriction _ hBarrier.le))
  obtain ⟨reactive, hInterval, hRoot⟩ := intermediate_value_Icc hBarrier.le hCont hBracket
  have hGrowing : 0 < reactive := by
    refine lt_of_le_of_ne hInterval.1 ?_
    intro hZero
    subst reactive
    exact (pow_pos hBarrier 2).ne' (by simpa [characteristic] using hRoot.symm)
  have hDenominator : 0 < reactive + friction reactive :=
    add_pos_of_pos_of_nonneg hGrowing (hFriction _ hGrowing.le)
  refine ⟨reactive, ⟨hGrowing, (eq_div_iff hDenominator.ne').2 ?_⟩, ?_⟩
  · calc
      reactive * (reactive + friction reactive) = characteristic reactive := by
        dsimp [characteristic]
        ring
      _ = ωBarrier ^ 2 := hRoot
  · rintro other ⟨hOther, hFixed⟩
    have hOtherDenominator : 0 < other + friction other :=
      add_pos_of_pos_of_nonneg hOther (hFriction _ hOther.le)
    have hOtherRoot : characteristic other = ωBarrier ^ 2 := by
      rw [← (eq_div_iff hOtherDenominator.ne').1 hFixed]
      dsimp [characteristic]
      ring
    exact hIncreasing.injOn hOther.le hGrowing.le (hOtherRoot.trans hRoot.symm)

/-- At the growing mode, transmission is the barrier frequency divided by the sum of the
reactive frequency and the transformed friction. It lies in `(0, 1]`. -/
theorem groteHynesTransmission_eq_and_bounds (ωBarrier reactive : ℝ) (friction : ℝ → ℝ)
    (hBarrier : 0 < ωBarrier) (hGrowing : 0 < reactive) (hFriction : 0 ≤ friction reactive)
    (hFrequency : reactive = ωBarrier ^ 2 / (reactive + friction reactive)) :
    groteHynesTransmission ωBarrier reactive = ωBarrier / (reactive + friction reactive) ∧
      0 < groteHynesTransmission ωBarrier reactive ∧
      groteHynesTransmission ωBarrier reactive ≤ 1 := by
  have hDenominator : 0 < reactive + friction reactive :=
    add_pos_of_pos_of_nonneg hGrowing hFriction
  have hProduct := (eq_div_iff hDenominator.ne').1 hFrequency
  have hFrequency_le : reactive ≤ ωBarrier := by
    by_contra! hTooLarge
    have hSquare := mul_self_lt_mul_self hBarrier.le hTooLarge
    nlinarith only [hSquare, hProduct, mul_nonneg hGrowing.le hFriction]
  unfold groteHynesTransmission
  refine ⟨?_, div_pos hGrowing hBarrier, (div_le_one hBarrier).2 hFrequency_le⟩
  exact (div_eq_div_iff hBarrier.ne' hDenominator.ne').2 (by simpa [pow_two] using hProduct)

/-- The modeled rate is positive and bounded above by the positive TST rate. -/
theorem groteHynesRate_bounds (ωBarrier reactive tstRate : ℝ) (friction : ℝ → ℝ)
    (hBarrier : 0 < ωBarrier) (hGrowing : 0 < reactive) (hFriction : 0 ≤ friction reactive)
    (hFrequency : reactive = ωBarrier ^ 2 / (reactive + friction reactive))
    (hTST : 0 < tstRate) :
    0 < groteHynesRate ωBarrier reactive tstRate ∧
      groteHynesRate ωBarrier reactive tstRate ≤ tstRate := by
  obtain ⟨_, hPositive, hAtMostOne⟩ :=
    groteHynesTransmission_eq_and_bounds ωBarrier reactive friction
      hBarrier hGrowing hFriction hFrequency
  exact ⟨mul_pos hPositive hTST, mul_le_of_le_one_left hTST.le hAtMostOne⟩

end Coelestis.RateTheory
