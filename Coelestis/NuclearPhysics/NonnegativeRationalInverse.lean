import Englib.Resources.Nuclear.PointKinetics
import Mathlib.Topology.Order.IntermediateValue

/-!
# NP-27 · Nonnegative inverse of a finite real rational sum

Consider the scalar function A x + Σᵢ Bᵢ x/(x+Cᵢ) with A and Cᵢ
positive and Bᵢ nonnegative. The imported monotonicity result gives
uniqueness, and continuity plus the lower linear comparison give existence
by the intermediate value theorem. This is a theorem about a real
function on the nonnegative half-line.
-/

namespace Coelestis.NuclearPhysics

open Englib.Nuclear Set

/-- Every nonnegative level has one nonnegative preimage under the imported rational sum. -/
theorem rational_sum_existsUnique_nonnegative {ι : Type} [Fintype ι]
    (D : Delayed ι) {y : ℝ} (hy : 0 ≤ y) :
    ∃! x : ℝ, 0 ≤ x ∧ D.inhour x = y := by
  let b := y / D.Λ
  have hb : 0 ≤ b := div_nonneg hy D.Λ_pos.le
  have hCont : ContinuousOn D.inhour (Icc 0 b) := by
    unfold Delayed.inhour
    apply (continuousOn_const.mul continuousOn_id).add
    exact continuousOn_finsetSum _ (fun i _ =>
      continuousOn_const.mul (continuousOn_id.div (continuousOn_id.add continuousOn_const)
        (fun x hx => (add_pos_of_nonneg_of_pos hx.1 (D.decay_pos i)).ne')))
  have hUpper : y ≤ D.inhour b := by
    have hLin : D.Λ * b = y := by
      dsimp [b]
      rw [mul_comm, div_mul_cancel₀ _ D.Λ_pos.ne']
    simpa only [hLin] using D.growth_le hb
  have hLevel : y ∈ Icc (D.inhour 0) (D.inhour b) :=
    ⟨by simpa only [D.inhour_zero] using hy, hUpper⟩
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hb hCont hLevel
  refine ⟨x, ⟨hx.1, hxy⟩, ?_⟩
  rintro z ⟨hz, hzy⟩
  exact D.inhour_strictMonoOn.injOn
    (fun i => add_pos_of_nonneg_of_pos hz (D.decay_pos i))
    (fun i => add_pos_of_nonneg_of_pos hx.1 (D.decay_pos i))
    (hzy.trans hxy.symm)

end Coelestis.NuclearPhysics
