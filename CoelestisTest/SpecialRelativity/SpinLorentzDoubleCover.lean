import Coelestis.SpecialRelativity.SpinLorentzDoubleCover

/-! The identity has an evenly covered neighborhood and its lifts are the two scalar signs. -/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C Set Topology

example : IsEvenlyCovered toRestrictedLorentzGroup 1
    (toRestrictedLorentzGroup ⁻¹' {(1 : LorentzGroup.restricted 3)}) :=
  spin_lorentz_map_isCoveringMap 1

example : toRestrictedLorentzGroup ⁻¹' {(1 : LorentzGroup.restricted 3)} =
    ({1, -1} : Set SL(2, ℂ)) := by
  ext M
  change toRestrictedLorentzGroup M ∈ ({1} : Set (LorentzGroup.restricted 3)) ↔ _
  rw [Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  exact (toLorentzGroup_eq_one_iff M).trans
    (or_congr (Subtype.ext_iff (a1 := M) (a2 := (1 : SL(2, ℂ)))).symm
      (Subtype.ext_iff (a1 := M) (a2 := (-1 : SL(2, ℂ)))).symm)

end Coelestis.SpecialRelativity
