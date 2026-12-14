import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.IntegralDomain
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

The rotation kernel embeds in the complex numbers and is therefore cyclic by the finite-subgroup
theorem for an integral domain. A reflection is an involution and conjugates each rotation to its
inverse. The two orientation cosets give the two constructors of Mathlib's dihedral group.
With an injective map into GL(2, ℤ), the rotation generator retains its order and SS-02.18 applies.

Catalogue id SY-01 (propositions SY-01.1 and SY-01.2).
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

private theorem planarRotations_cyclic (G : Subgroup PlanarOrthogonalGroup) [Finite G] :
    IsCyclic (planarRotations G) := by
  let rotationHom : planarRotations G →* Circle :=
    { toFun := fun g => g.val.val.left
      map_one' := rfl
      map_mul' := fun g h => by
        have hg : g.val.val.right = 1 := g.property
        change (g.val.val * h.val.val).left = g.val.val.left * h.val.val.left
        simp [hg] }
  have hrotation : Function.Injective rotationHom := by
    intro g h he
    apply Subtype.ext
    apply Subtype.ext
    exact SemidirectProduct.ext he (g.property.trans h.property.symm)
  exact isCyclic_of_injective_ringHom (Circle.coeHom.comp rotationHom)
    (Circle.coe_injective.comp hrotation)

/-- Every finite planar point group is cyclic when all its elements preserve orientation,
and dihedral with the stated rotation order when it contains a reflection. -/
theorem planar_point_group_classification (G : Subgroup PlanarOrthogonalGroup) [Finite G] :
    let n := Nat.card (planarRotations G)
    0 < n ∧
      (planarRotations G = ⊤ → Nonempty (G ≃* Multiplicative (ZMod n))) ∧
      (planarRotations G ≠ ⊤ → Nonempty (G ≃* DihedralGroup n)) := by
  let R := planarRotations G
  let n := Nat.card R
  let e : Multiplicative (ZMod n) ≃* R := zmodCyclicMulEquiv (planarRotations_cyclic G)
  change 0 < n ∧ (R = ⊤ → _) ∧ (R ≠ ⊤ → _)
  refine ⟨Nat.card_pos, ?_, ?_⟩
  · intro h
    exact ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr h.symm)).trans e.symm⟩
  · intro h
    classical
    obtain ⟨s, hs⟩ : ∃ s : G, s ∉ R := by
      by_contra! hall
      exact h ((Subgroup.eq_top_iff' R).mpr hall)
    let o : G →* Multiplicative (ZMod 2) := SemidirectProduct.rightHom.comp G.subtype
    let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have horient : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = t := by decide
    have ht : t ≠ 1 := by decide
    have htt : t * t = 1 := by decide
    have hst : o s = t := (horient (o s)).resolve_left hs
    have hs_sq : s * s = 1 := by
      apply Subtype.ext
      apply SemidirectProduct.ext
      · change s.val.left * planarOrientation (o s) s.val.left = 1
        simp [hst, planarOrientation, ht]
      · change o s * o s = 1
        rw [hst, htt]
    let rot : Multiplicative (ZMod n) →* G := R.subtype.comp e.toMonoidHom
    have hrot : Function.Injective rot := Subtype.val_injective.comp e.injective
    have horot (i : Multiplicative (ZMod n)) : o (rot i) = 1 := (e i).property
    have hconj (i : Multiplicative (ZMod n)) : rot i * s = s * rot i⁻¹ := by
      apply Subtype.ext
      apply SemidirectProduct.ext
      · change (rot i).val.left * planarOrientation (o (rot i)) s.val.left =
          s.val.left * planarOrientation (o s) (rot i⁻¹).val.left
        rw [horot i, hst]
        have hi : (rot i).val.right = 1 := horot i
        have h_inv : (rot i⁻¹).val = (rot i).val⁻¹ :=
          congrArg Subtype.val (rot.map_inv i)
        rw [h_inv, SemidirectProduct.inv_left, hi]
        simp [planarOrientation, ht, mul_comm]
      · change o (rot i) * o s = o s * o (rot i⁻¹)
        simp [horot]
    have hsub (i j : ZMod n) :
        rot (Multiplicative.ofAdd (j - i)) =
          (rot (Multiplicative.ofAdd i))⁻¹ * rot (Multiplicative.ofAdd j) := by
      calc
        rot (Multiplicative.ofAdd (j - i)) =
            rot (Multiplicative.ofAdd (-i + j)) := by
              rw [sub_eq_add_neg, add_comm j]
        _ = rot (Multiplicative.ofAdd (-i)) * rot (Multiplicative.ofAdd j) :=
          rot.map_mul (Multiplicative.ofAdd (-i)) (Multiplicative.ofAdd j)
        _ = (rot (Multiplicative.ofAdd i))⁻¹ * rot (Multiplicative.ofAdd j) :=
          congrArg (fun g : G => g * rot (Multiplicative.ofAdd j))
            (rot.map_inv (Multiplicative.ofAdd i))
    let f : DihedralGroup n →* G :=
      { toFun := fun
          | .r i => rot (Multiplicative.ofAdd i)
          | .sr i => s * rot (Multiplicative.ofAdd i)
        map_one' := rot.map_one
        map_mul' := by
          rintro (i | i) (j | j)
          · exact rot.map_mul _ _
          · change s * rot (Multiplicative.ofAdd (j - i)) =
              rot (Multiplicative.ofAdd i) * (s * rot (Multiplicative.ofAdd j))
            rw [hsub, ← mul_assoc (rot _) s, hconj, rot.map_inv, mul_assoc]
          · change s * rot (Multiplicative.ofAdd (i + j)) =
              (s * rot (Multiplicative.ofAdd i)) * rot (Multiplicative.ofAdd j)
            rw [mul_assoc, ← map_mul]
            rfl
          · change rot (Multiplicative.ofAdd (j - i)) =
              (s * rot (Multiplicative.ofAdd i)) * (s * rot (Multiplicative.ofAdd j))
            rw [hsub, mul_assoc s (rot _), ← mul_assoc (rot _) s, hconj, rot.map_inv,
              mul_assoc s (rot _)⁻¹, ← mul_assoc s s, hs_sq, one_mul] }
    refine ⟨(MulEquiv.ofBijective f ⟨?_, ?_⟩).symm⟩
    · rintro (i | i) (j | j) hij
      · exact congrArg DihedralGroup.r (congrArg Multiplicative.toAdd (hrot hij))
      · exfalso
        change rot (Multiplicative.ofAdd i) = s * rot (Multiplicative.ofAdd j) at hij
        have he := congrArg o hij
        apply ht
        simpa [horot, hst] using he.symm
      · exfalso
        change s * rot (Multiplicative.ofAdd i) = rot (Multiplicative.ofAdd j) at hij
        have he := congrArg o hij
        apply ht
        simpa [horot, hst] using he
      · change s * rot (Multiplicative.ofAdd i) = s * rot (Multiplicative.ofAdd j) at hij
        exact congrArg DihedralGroup.sr (congrArg Multiplicative.toAdd
          (hrot (mul_left_cancel hij)))
    · intro g
      rcases horient (o g) with hg | hg
      · let r : R := ⟨g, hg⟩
        refine ⟨DihedralGroup.r (e.symm r).toAdd, ?_⟩
        change (e (e.symm r)).val = g
        simp [r]
      · have hg' : o (s⁻¹ * g) = 1 := by simp [hst, hg]
        let r : R := ⟨s⁻¹ * g, hg'⟩
        refine ⟨DihedralGroup.sr (e.symm r).toAdd, ?_⟩
        change s * (e (e.symm r)).val = g
        simp [r]

/-- If the group has a faithful representation on a rank-two integral lattice, the rotation
order lies in the planar crystallographic list. -/
theorem planar_crystallographic_rotation_order (G : Subgroup PlanarOrthogonalGroup) [Finite G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ) (hρ : Function.Injective ρ) :
    Nat.card (planarRotations G) ∈ ({1, 2, 3, 4, 6} : Set ℕ) := by
  obtain ⟨r, hr⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (planarRotations_cyclic G)
  have hinj : Function.Injective (ρ.comp (planarRotations G).subtype) :=
    hρ.comp Subtype.val_injective
  rw [← Crystallographic.finiteOrders_two]
  exact ⟨Nat.card_pos, ρ r.val, (orderOf_injective _ hinj r).trans hr⟩

end Coelestis.Symmetry
