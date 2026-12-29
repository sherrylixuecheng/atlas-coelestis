import Coelestis.ManyBody.FiniteCARMajoranaUniversal

/-! The one-mode Pauli matrices furnish the Majorana hypotheses and regenerate the
identity homomorphism of the two-by-two matrix algebra. -/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Fermionic

example :
    (∀ a : MajoranaIndex 1, star (majorana a) = majorana a) ∧
    (∀ a : MajoranaIndex 1, majorana a * majorana a = 1) ∧
    (∀ a b : MajoranaIndex 1, a ≠ b → majorana a * majorana b = -(majorana b * majorana a)) := by
  exact ⟨majorana_conjTranspose, majorana_mul_self, fun _ _ h => majorana_mul_comm_of_ne h.symm⟩

example (φ : Matrix (FockIndex 1) (FockIndex 1) ℂ →⋆ₐ[ℂ]
    Matrix (FockIndex 1) (FockIndex 1) ℂ)
    (hGen : ∀ a : MajoranaIndex 1, φ (majorana a) = majorana a)
    (M : Matrix (FockIndex 1) (FockIndex 1) ℂ) : φ M = M := by
  obtain ⟨ψ, _, hUnique⟩ :=
    finite_car_existsUnique_starAlgHom (n := 1) majorana majorana_conjTranspose
      majorana_mul_self (fun _ _ h => majorana_mul_comm_of_ne h.symm)
  have hφ : φ = ψ := hUnique φ hGen
  have hId : StarAlgHom.id ℂ (Matrix (FockIndex 1) (FockIndex 1) ℂ) = ψ :=
    hUnique _ (fun _ => rfl)
  rw [hφ, ← hId]
  rfl

end Coelestis.ManyBody
