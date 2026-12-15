import Coelestis.ClassicalDynamics.BennettAcceptanceRatio

/-!
# MD-13 · Known answers for BAR and MBAR

Two states with exchanged Boltzmann masses have equal opposite-state
responsibilities for samples at their respective modes. A second example
checks the optimized variance for two distinct distributions on two points.
-/

namespace CoelestisTest.ClassicalDynamics
open Coelestis.ClassicalDynamics
open scoped BigOperators

private noncomputable def symmetricMass (i x : Bool) : ℝ := if i = x then 2 / 3 else 1 / 3

example :
    (∀ i, (∑ s : Unit ⊕ Unit, symmetricMass i (Sum.elim (fun _ => false) (fun _ => true) s) /
      mbarDenominator symmetricMass (fun _ => 1) (Sum.elim (fun _ => false) (fun _ => true) s)) = 1) := by
  have hPos (i x : Bool) : 0 < symmetricMass i x := by
    cases i <;> cases x <;> norm_num [symmetricMass]
  have hBar := mbar_two_state_iff_bar (fun (_ : Unit) => false) (fun (_ : Unit) => true)
    symmetricMass hPos
  have hCount : (fun i : Bool => if i then (Fintype.card Unit : ℝ) else Fintype.card Unit) =
      fun _ => 1 := by funext i; cases i <;> simp
  dsimp only at hBar
  rw [hCount] at hBar
  apply hBar.mpr
  norm_num [mbarResponsibility, mbarDenominator, symmetricMass]

private noncomputable def mass₀ (x : Bool) : ℝ := if x then 2 / 3 else 1 / 3
private noncomputable def mass₁ (_ : Bool) : ℝ := 1 / 2

example : (∑ x, mass₀ x * mass₁ x * 2) = 1 := by norm_num [mass₀, mass₁]

example :
    barLinearizedVariance mass₀ mass₁ 1 1
      (fun x => (barMixture mass₀ mass₁ 1 1 x * barOverlap mass₀ mass₁ 1 1)⁻¹) = 1 / 17 := by
  norm_num [barLinearizedVariance, barMixture, barOverlap, mass₀, mass₁]

end CoelestisTest.ClassicalDynamics
