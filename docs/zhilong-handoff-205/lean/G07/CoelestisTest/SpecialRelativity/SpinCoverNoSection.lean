import Coelestis.SpecialRelativity.SpinCoverNoSection

/-!
# SR-14 · Tests

A set-theoretic section exists because the map is surjective; none is continuous.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.SpecialRelativity

open Coelestis.SpecialRelativity

open Lorentz Lorentz.SL2C in
/-- Every section, in particular one obtained by choice, is discontinuous. -/
example : ¬ Continuous fun Λ : LorentzGroup.restricted 3 =>
    (Function.surjInv toRestrictedLorentzGroup_surjective Λ).1 := fun h =>
  no_continuous_spin_section ⟨_, h, Function.surjInv_eq toRestrictedLorentzGroup_surjective⟩

/-- Known answer: the lift starts at the identity matrix. -/
example : (axialSpinRotation 0).1 0 0 = 1 := by simp [axialSpinRotation]

end CoelestisTest.SpecialRelativity
