import Coelestis.QuantumFieldTheory.SingleModeFieldClosure

/-! QF-01 vacuum coefficient and graph closure witness. -/

set_option autoImplicit false
open BosonicLean.Fock

namespace Coelestis.QuantumFieldTheory

example : singleModeEmbed (singleModeField (Finsupp.single 0 1)) 1 = 1 := by
  rw [single_mode_field_coordinate]
  norm_num [sqrtC]

example : (0, 0) ∈ closure (Set.range fun v =>
    (singleModeEmbed v, singleModeEmbed (singleModeField v))) := by
  exact subset_closure ⟨0, by simp⟩

end Coelestis.QuantumFieldTheory
