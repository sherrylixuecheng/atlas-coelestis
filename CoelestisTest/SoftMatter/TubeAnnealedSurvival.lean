import Coelestis.SoftMatter.TubeAnnealedSurvival

/-! A reversal retains original bond 1, whereas two rightward hops erase
the complete original two-bond tube. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private def reversalSigns (k : ℕ) : Bool := decide (k = 0)

example : ∀ i ≤ 2, ∀ j ≤ 2,
    tubeSignedContour i reversalSigns - tubeSignedContour j reversalSigns < (2 : ℤ) := by
  apply (tube_annealed_original_bond_survival 2 (by decide) 2 reversalSigns).1
  exact ⟨1, by decide, by decide⟩

example : ¬ ∃ i ∈ tubeWindowBonds 2 (fun _ => true) 2, i < 2 := by
  intro h
  have hSpan := (tube_annealed_original_bond_survival 2 (by decide) 2 (fun _ => true)).1 h
  have hEndpoints := hSpan 2 (by decide) 0 (by decide)
  norm_num [tubeSignedContour] at hEndpoints

end Coelestis.SoftMatter
