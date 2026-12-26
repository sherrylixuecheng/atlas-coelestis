import Coelestis.Symmetry.OctahedralPeriodicity

/-! # Tests: SY-12 (extension draft) · Crystal-field branching for every angular momentum

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Symmetry

open Coelestis.Symmetry Matrix

/-- Known answer: the `d` shell contains `E` once, so `l = 14` contains it `1 + 2 = 3` times. -/
example : octahedralInner (sphericalCharacter 14) (octahedralCharacter .E) = 3 := by
  have h := octahedral_multiplicity_add_twelve 2 .E
  have hd := d_orbital_branching.2 .E
  have hDim : octahedralCharacter .E 1 = 2 := by decide
  rw [hd, hDim] at h
  norm_num at h
  exact h

/-- Known answer: the `d` shell has no `T₁`, and `l = 14` has it three times. -/
example : octahedralInner (sphericalCharacter 14) (octahedralCharacter .T1) = 3 := by
  have h := octahedral_multiplicity_add_twelve 2 .T1
  have hd := d_orbital_branching.2 .T1
  have hDim : octahedralCharacter .T1 1 = 3 := by decide
  rw [hd, hDim] at h
  norm_num at h
  exact h

end CoelestisTest.Symmetry
