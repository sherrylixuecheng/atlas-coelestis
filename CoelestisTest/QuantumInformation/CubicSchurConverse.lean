import Coelestis.QuantumInformation.CubicSchurConverse

/-!
The equivalence applies over `ZMod 5`; in characteristic three `6 = 0`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The coefficient hypothesis holds over `ZMod 5`. -/
example (α : Fin 2 → ZMod 5) (C : Submodule (ZMod 5) (Fin 2 → ZMod 5))
    (h : ∀ c ∈ C, ∀ u ∈ C, ∀ v ∈ C, (∑ i, α i * c i * u i * v i) = 0) :
    ∀ c ∈ C, ∀ u ∈ C, (∑ i, α i * (u i + c i) ^ 3) = ∑ i, α i * (u i) ^ 3 :=
  (cubic_schur_defect_iff (by decide) le_rfl α).mpr h

/-- It fails over `ZMod 3`. -/
example : (6 : ZMod 3) = 0 := by decide

end Coelestis.QuantumInformation.Test
