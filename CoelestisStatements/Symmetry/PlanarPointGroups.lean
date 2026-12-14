import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Solution

/-!
# SY-01 · Finite planar point groups

In complex coordinates a plane rotation is multiplication by a unit complex number, and an
orientation-reversing orthogonal map is multiplication by a unit complex number after conjugation.
Conjugation inverts rotations. Thus the model uses the semidirect product of the unit circle with the
two-element orientation group. The finite subgroups are cyclic or dihedral according to whether
they contain a reflection. A faithful integral rank-two representation restricts the order of the
rotation subgroup to 1, 2, 3, 4 or 6. This version treats the planar case, with no three-dimensional
or continuous-group classification.
-/

namespace Coelestis.Symmetry

/-- The nontrivial orientation acts on the circle by inversion (complex conjugation). -/
noncomputable def planarOrientation : Multiplicative (ZMod 2) →* MulAut Circle where
  toFun s := if s = 1 then 1 else MulEquiv.inv Circle
  map_one' := by simp
  map_mul' s t := by
    have casesOrientation : ∀ x : Multiplicative (ZMod 2),
        x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
    have hn : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have hs : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) *
        Multiplicative.ofAdd 1 = 1 := by decide
    rcases casesOrientation s with rfl | rfl <;> rcases casesOrientation t with rfl | rfl <;>
      simp [hn, hs]
    apply MulEquiv.ext
    intro z
    exact (inv_inv z).symm

/-- Orthogonal maps fixing the origin, represented in complex coordinates. An element
`⟨u, 1⟩` acts by `z ↦ u * z`, while `⟨u, s⟩` for `s ≠ 1` acts by `z ↦ u * conj z`. -/
abbrev PlanarOrthogonalGroup := Circle ⋊[planarOrientation] Multiplicative (ZMod 2)

/-- The orientation-preserving subgroup of a planar point group. -/
noncomputable def planarRotations (G : Subgroup PlanarOrthogonalGroup) : Subgroup G :=
  (SemidirectProduct.rightHom.comp G.subtype).ker

/-- Every finite planar point group is cyclic when all its elements preserve orientation,
and dihedral with the stated rotation order when it contains a reflection. -/
theorem planar_point_group_classification (G : Subgroup PlanarOrthogonalGroup) [Finite G] :
    let n := Nat.card (planarRotations G)
    0 < n ∧
      (planarRotations G = ⊤ → Nonempty (G ≃* Multiplicative (ZMod n))) ∧
      (planarRotations G ≠ ⊤ → Nonempty (G ≃* DihedralGroup n)) := by
  sorry

/-- If the group has a faithful representation on a rank-two integral lattice, the rotation
order lies in the planar crystallographic list. -/
theorem planar_crystallographic_rotation_order (G : Subgroup PlanarOrthogonalGroup) [Finite G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ) (hρ : Function.Injective ρ) :
    Nat.card (planarRotations G) ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  sorry

end Coelestis.Symmetry
