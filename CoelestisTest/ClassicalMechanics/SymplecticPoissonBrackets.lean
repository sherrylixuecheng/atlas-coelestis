import Coelestis.ClassicalMechanics.SymplecticPoissonBrackets

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

example : ∀ u v : (Fin 1 ⊕ Fin 1) → ℝ,
    ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ *ᵥ u) ⬝ᵥ
      (J (Fin 1) ℝ *ᵥ ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ *ᵥ v)) =
        u ⬝ᵥ (J (Fin 1) ℝ *ᵥ v) :=
  (symplectic_iff_preserves_poisson_pairing 1).mp (Submonoid.one_mem _)

end Coelestis.ClassicalMechanics
