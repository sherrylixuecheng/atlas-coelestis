import CoelestisStatements.Symmetry.OctahedralBranching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# SY-12 (extension draft) · Crystal-field branching for every angular momentum

**Theory and setting.** Branching of the rotation character of angular momentum `l` into the
irreducible characters of the octahedral rotation group `O`, with the definitions of
`OctahedralBranching` (SY-23).

**Result.** For every `l` and every irreducible character `Γ`, the multiplicity of `Γ` at `l + 12`
is
the multiplicity at `l` plus the dimension of `Γ`. The twelve cases `l = 0, …, 11` therefore
determine the splitting of every shell.

**Proof sketch.** A rotation in `O` other than the identity has trace `−1, 0, 1`, so `u = 2 cos θ`
is
`−2, −1, 0`. The sequence `2 cos(mθ)` then has period `2, 3, 4`, and any twelve consecutive terms
sum to zero. For the identity the twelve terms are all `2`.

**Not covered.** Level energies and their order, and the improper elements of `O_h` and `T_d`.

Catalogue id: SY-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry

open Finset

/-- On `O`, raising `l` by twelve adds `24` to the rotation character at the identity and nothing
elsewhere. -/
theorem sphericalCharacter_add_twelve (l : ℕ) (R : Matrix (Fin 3) (Fin 3) ℤ)
    (hR : R ∈ octahedralRotations) :
    sphericalCharacter (l + 12) R = sphericalCharacter l R + if R = 1 then 24 else 0 := by
  sorry

/-- **Periodicity of octahedral branching.** The multiplicity of `Γ` at `l + 12` exceeds the one at
`l` by the dimension of `Γ`. -/
theorem octahedral_multiplicity_add_twelve (l : ℕ) (Γ : OctahedralIrrep) :
    octahedralInner (sphericalCharacter (l + 12)) (octahedralCharacter Γ) =
      octahedralInner (sphericalCharacter l) (octahedralCharacter Γ) +
        (octahedralCharacter Γ 1 : ℚ) := by
  sorry

end Coelestis.Symmetry
