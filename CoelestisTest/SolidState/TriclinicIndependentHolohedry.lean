import CoelestisStatements.SolidState.TriclinicIndependentHolohedry

/-! # SS-52 · Positive witnesses, coefficient placement and exclusion of an axis flip -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

example : ∃ g : Fin 6 → ℝ, LinearIndependent ℚ g ∧ (triclinicGram g).PosDef := by
  obtain ⟨t, _, _, hIndependent, hPositive⟩ := triclinic_gram_positive_independent_exists
  exact ⟨fun i => t ^ (i : ℕ), hIndependent, hPositive⟩

example (g : Fin 6 → ℝ) :
    (triclinicGram g) 2 0 = g 4 ∧ (triclinicGram g) 1 1 = g 1 := ⟨rfl, rfl⟩

private def flipOneAxis : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

example (g : Fin 6 → ℝ) (hg : LinearIndependent ℚ g) :
    ¬ ((cpgCast flipOneAxis)ᵀ * triclinicGram g * cpgCast flipOneAxis = triclinicGram g) := by
  rw [triclinic_gram_stabilizer g hg flipOneAxis]
  decide +kernel

end Coelestis.SolidState
