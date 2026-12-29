import CoelestisStatements.SolidState.MonoclinicIndependentHolohedry

/-! # SS-53 · Explicit reflections in both bases and a positive witness -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

example : ∃ g : Fin 4 → ℝ, LinearIndependent ℚ g ∧
    (monoclinicGram g).PosDef ∧ (monoclinicCenteredGram g).PosDef :=
  monoclinic_gram_positive_independent_exists

example (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g) :
    (cpgCast monoclinicCenteredReflection)ᵀ * monoclinicCenteredGram g *
      cpgCast monoclinicCenteredReflection = monoclinicCenteredGram g :=
  (monoclinic_centered_gram_stabilizer g hg monoclinicCenteredReflection).mpr
    (Or.inr (Or.inr (Or.inl rfl)))

example (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g) :
    (cpgCast monoclinicAxialReflection)ᵀ * monoclinicGram g *
      cpgCast monoclinicAxialReflection = monoclinicGram g :=
  (monoclinic_primitive_gram_stabilizer g hg monoclinicAxialReflection).mpr
    (Or.inr (Or.inr (Or.inl rfl)))

example : monoclinicCenteredReflection 0 2 = 1 ∧ monoclinicCenteredReflection 1 1 = 1 ∧
    monoclinicAxialReflection 2 2 = -1 := by decide

end Coelestis.SolidState
