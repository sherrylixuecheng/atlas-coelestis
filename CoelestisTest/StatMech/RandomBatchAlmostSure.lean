import Coelestis.StatMech.RandomBatchAlmostSure

/-! # A positive-probability early hit is compatible with eventual avoidance. -/
namespace CoelestisTest.StatMech

open Coelestis.StatMech Filter MeasureTheory Set

local instance : MeasurableSpace PUnit := ⊤

private def trial : ℕ → Set PUnit := fun k => if k = 0 then univ else ∅

example : (Measure.dirac PUnit.unit) (trial 0) = 1 := by simp [trial]

example : ∀ᵐ w ∂(Measure.dirac PUnit.unit), ∀ᶠ k in atTop, w ∉ trial k := by
  apply random_batch_ae_avoidance _ (fun k => k + 1)
  · exact Eventually.of_forall fun _ => le_rfl
  · refine ⟨1, one_pos, eventually_atTop.mpr ⟨1, ?_⟩⟩
    intro k hk
    have hne : k ≠ 0 := by omega
    simpa [trial, hne] using
      (Real.rpow_nonneg (show 0 ≤ ((k + 1 : ℕ) : ℝ) by positivity) (-2 : ℝ))

end CoelestisTest.StatMech
