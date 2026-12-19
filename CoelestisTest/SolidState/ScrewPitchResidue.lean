import Coelestis.SolidState.ScrewPitchResidue

/-! SS-03 · The half-turn has no splitting at pitch 1/2. Pitch 3/2
represents the same class, and a full-turn translation can be removed. -/

set_option autoImplicit false
namespace Coelestis.SolidState

private def transverseHalfTurn : (ℝ × ℝ) →+ (ℝ × ℝ) := -AddMonoidHom.id _

private lemma halfTurn_period (v : ℝ × ℝ) :
    (transverseHalfTurn : (ℝ × ℝ) → (ℝ × ℝ))^[2] v = v := by
  change - -v = v
  exact neg_neg v

example (L : AddSubgroup (ℝ × ℝ)) :
    ¬ ∃ u : L, ∃ m : ℤ, ∀ x, (screwPitchLift transverseHalfTurn 2 1 u m)^[2] x = x := by
  rw [screwPitchLift_splits_iff transverseHalfTurn L 2 (by decide) halfTurn_period]
  decide

example (L : AddSubgroup (ℝ × ℝ)) :
    ∃ u : L, ∃ m : ℤ, screwPitchLift transverseHalfTurn 2 1 u m =
      screwPitchLift transverseHalfTurn 2 3 0 0 :=
  (screwPitchLift_equiv_iff transverseHalfTurn L 2 (by decide) 1 3).mpr (by decide)

example (L : AddSubgroup (ℝ × ℝ)) :
    ∃ u : L, ∃ m : ℤ, ∀ x, (screwPitchLift transverseHalfTurn 2 2 u m)^[2] x = x :=
  (screwPitchLift_splits_iff transverseHalfTurn L 2 (by decide) halfTurn_period 2).mpr (by decide)

end Coelestis.SolidState
