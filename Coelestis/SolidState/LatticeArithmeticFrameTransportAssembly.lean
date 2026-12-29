import Coelestis.SolidState.SellingHolohedry
import Coelestis.SolidState.TriclinicConventionalCellAssembly

/-!
# Arithmetic conjugacy in physical and conventional coordinates (SS-11)

Arithmetic equivalence carries the lattice and conjugates its entire linear
holohedry. Pulling two lattices and the two groups back by their own real
coordinate frames preserves this relation in both directions. Identical
normalized lattice and action sets therefore give actual arithmetic
equivalence even for different physical metrics.

For order-two lattices the entire action set is identity and inversion.
It has this same form in every real basis, and the integer lattice
coordinates in a primitive basis are independent of the metric. The
triclinic case gives an unconditional same-type equivalence.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)

section Frames
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The transported action of a real linear coordinate equivalence. -/
def conjugatedLatticeAction (e : E ≃ₗ[ℝ] F) (g : E → E) : F → F :=
  e ∘ g ∘ e.symm

/-- Arithmetic equivalence of two lattices with their full action sets in a common ambient
real vector space. -/
def LinearLatticeArithmeticEquiv (L K : Set E) (G H : Set (E → E)) : Prop :=
  ∃ e : E ≃ₗ[ℝ] E, e '' L = K ∧ conjugatedLatticeAction e '' G = H

end Frames

/-- The underlying functions of the actual linear lattice isometries. -/
def actualLatticeActions (L : Submodule ℤ E3) : Set (E3 → E3) :=
  Set.range (fun f : LatticeIsometry L => (f.val : E3 → E3))

/-- Arithmetic equivalence of actual rank-three Euclidean lattices. -/
def ActualLatticeArithmeticEquiv (L K : Submodule ℤ E3) : Prop :=
  LinearLatticeArithmeticEquiv (L : Set E3) (K : Set E3) (actualLatticeActions L) (actualLatticeActions K)

section Frames
variable {E F W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup W] [Module ℝ W]

private lemma action_trans (e : E ≃ₗ[ℝ] F) (f : F ≃ₗ[ℝ] W) :
    conjugatedLatticeAction (e.trans f) = conjugatedLatticeAction f ∘ conjugatedLatticeAction e := by
  funext g x
  rfl

private lemma action_refl :
    conjugatedLatticeAction (LinearEquiv.refl ℝ E) = id := by
  funext g x
  rfl

private lemma frame_arithmetic_equiv_map
    (p q : E ≃ₗ[ℝ] F) (L K : Set E) (G H : Set (E → E))
    (h : LinearLatticeArithmeticEquiv L K G H) :
    LinearLatticeArithmeticEquiv (p '' L) (q '' K)
      (conjugatedLatticeAction p '' G) (conjugatedLatticeAction q '' H) := by
  obtain ⟨e, hL, hG⟩ := h
  let f := p.symm.trans (e.trans q)
  have hComp : p.trans f = e.trans q := by
    ext x
    simp [f]
  refine ⟨f, ?_, ?_⟩
  · calc
      f '' (p '' L) = q '' (e '' L) := by
        simp only [Set.image_image, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, f]
      _ = _ := by rw [hL]
  · calc
      conjugatedLatticeAction f '' (conjugatedLatticeAction p '' G) =
          conjugatedLatticeAction (p.trans f) '' G := by
        simp only [Set.image_image, action_trans p f, Function.comp_def]
      _ = conjugatedLatticeAction q '' (conjugatedLatticeAction e '' G) := by
        simp only [hComp, Set.image_image, action_trans e q, Function.comp_def]
      _ = _ := by rw [hG]

/-- Arithmetic equivalence is invariant under independently chosen real coordinate frames. -/
theorem linear_lattice_arithmetic_equiv_in_frames
    (p q : E ≃ₗ[ℝ] F) (L K : Set E) (G H : Set (E → E)) :
    LinearLatticeArithmeticEquiv
      (p '' L) (q '' K) (conjugatedLatticeAction p '' G) (conjugatedLatticeAction q '' H) ↔
      LinearLatticeArithmeticEquiv L K G H := by
  constructor
  · intro h
    have he := frame_arithmetic_equiv_map p.symm q.symm _ _ _ _ h
    have hUndo (r : E ≃ₗ[ℝ] F) (A : Set (E → E)) :
        conjugatedLatticeAction r.symm '' (conjugatedLatticeAction r '' A) = A := by
      calc
        _ = conjugatedLatticeAction (r.trans r.symm) '' A := by
          simp only [Set.image_image, action_trans r r.symm, Function.comp_def]
        _ = _ := by rw [LinearEquiv.self_trans_symm, action_refl, Set.image_id]
    rw [hUndo, hUndo] at he
    simpa only [Set.image_image, LinearEquiv.symm_apply_apply, Set.image_id'] using he
  · exact frame_arithmetic_equiv_map p q L K G H

end Frames

/-- Physical arithmetic equivalence holds exactly when the two normalized grids and
their complete normalized action sets are arithmetically equivalent. -/
theorem actual_lattice_arithmetic_equiv_in_frames
    (L K : Submodule ℤ E3) (p q : V3 ≃ₗ[ℝ] E3)
    (S T : Set V3) (G H : Set (V3 → V3))
    (hL : p '' S = (L : Set E3)) (hK : q '' T = (K : Set E3))
    (hG : conjugatedLatticeAction p '' G = actualLatticeActions L)
    (hH : conjugatedLatticeAction q '' H = actualLatticeActions K) :
    ActualLatticeArithmeticEquiv L K ↔ LinearLatticeArithmeticEquiv S T G H := by
  rw [ActualLatticeArithmeticEquiv, ← hL, ← hK, ← hG, ← hH]
  exact linear_lattice_arithmetic_equiv_in_frames p q S T G H

/-- Identical normalized lattice and holohedry action sets supply a genuine
arithmetic equivalence of the physical lattices. -/
theorem actual_lattice_arithmetic_equiv_of_same_frame_model
    (L K : Submodule ℤ E3) (p q : V3 ≃ₗ[ℝ] E3) (S : Set V3) (G : Set (V3 → V3))
    (hL : p '' S = (L : Set E3)) (hK : q '' S = (K : Set E3))
    (hG : conjugatedLatticeAction p '' G = actualLatticeActions L)
    (hH : conjugatedLatticeAction q '' G = actualLatticeActions K) :
    ActualLatticeArithmeticEquiv L K := by
  apply (actual_lattice_arithmetic_equiv_in_frames L K p q S S G G hL hK hG hH).mpr
  exact ⟨LinearEquiv.refl ℝ V3, Set.image_id S, by rw [action_refl, Set.image_id]⟩

private lemma actions_ncard_eq (L : Submodule ℤ E3) :
    (actualLatticeActions L).ncard = Nat.card (LatticeIsometry L) := by
  refine Set.ncard_range_of_injective ?_
  intro f g h
  apply Subtype.ext
  exact LinearIsometry.ext (congrFun h)

/-- Arithmetic equivalence of actual lattices preserves their full holohedry orders. -/
theorem actual_lattice_arithmetic_equiv_holohedry_order
    (L K : Submodule ℤ E3) (h : ActualLatticeArithmeticEquiv L K) :
    Nat.card (LatticeIsometry L) = Nat.card (LatticeIsometry K) := by
  obtain ⟨e, _, hG⟩ := h
  have hInj : Function.Injective (conjugatedLatticeAction e) := by
    intro f g he
    funext x
    have h := congrArg (fun y : E3 → E3 => e.symm (y (e x))) he
    simpa [conjugatedLatticeAction] using h
  rw [← actions_ncard_eq L, ← actions_ncard_eq K, ← hG, Set.ncard_image_of_injective _ hInj]

private lemma order2_full_actions (L : Submodule ℤ E3) (hCard : Nat.card (LatticeIsometry L) = 2) :
    actualLatticeActions L = {id, fun x : E3 => -x} := by
  let i : LatticeIsometry L :=
    ⟨(LinearIsometryEquiv.refl ℝ E3).toLinearIsometry, fun _ h => h, fun x hx => ⟨x, hx, rfl⟩⟩
  let j : LatticeIsometry L :=
    ⟨(LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3).toLinearIsometry,
      fun _ h => L.neg_mem h, fun x hx => ⟨-x, L.neg_mem hx, neg_neg x⟩⟩
  have hDistinct : (id : E3 → E3) ≠ fun x : E3 => -x := by
    intro h
    have he := congrArg (fun x : E3 => x 0) (congrFun h (EuclideanSpace.single 0 1))
    norm_num [PiLp.single_apply] at he
  have hSub : ({id, fun x : E3 => -x} : Set (E3 → E3)) ⊆ actualLatticeActions L := by
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  have hFinite : (actualLatticeActions L).Finite := by
    have : Finite (LatticeIsometry L) := Nat.finite_of_card_ne_zero (by rw [hCard]; decide)
    exact Set.finite_range _
  apply (Set.eq_of_subset_of_ncard_le hSub ?_ hFinite).symm
  rw [actions_ncard_eq, hCard, Set.ncard_pair hDistinct]

private lemma normalized_order2_actions (L : Submodule ℤ E3) (p : V3 ≃ₗ[ℝ] E3)
    (hCard : Nat.card (LatticeIsometry L) = 2) :
    conjugatedLatticeAction p '' ({id, fun x : V3 => -x} : Set (V3 → V3)) =
      actualLatticeActions L := by
  rw [order2_full_actions L hCard, Set.image_insert_eq, Set.image_singleton]
  have hi : conjugatedLatticeAction p id = id := by funext x; simp [conjugatedLatticeAction]
  have hj : conjugatedLatticeAction p (fun x => -x) = fun x => -x := by
    funext x
    simp [conjugatedLatticeAction]
  rw [hi, hj]

private lemma normalized_primitive_points (b : Module.Basis (Fin 3) ℝ E3) :
    b.equivFun.symm '' Set.range (fun z : Fin 3 → ℤ => (show V3 from fun i => (z i : ℝ))) =
      (Submodule.span ℤ (Set.range b) : Set E3) := by
  ext x
  rw [Set.mem_image]
  change (∃ v ∈ Set.range (fun z : Fin 3 → ℤ => (show V3 from fun i => (z i : ℝ))),
    b.equivFun.symm v = x) ↔ x ∈ Submodule.span ℤ (Set.range b)
  rw [b.mem_span_iff_repr_mem ℤ]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩ i
    refine ⟨z i, ?_⟩
    exact congrFun (b.equivFun.apply_symm_apply fun j => (z j : ℝ)).symm i
  · intro h
    choose z hz using h
    refine ⟨_, ⟨z, rfl⟩, ?_⟩
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply]
    exact funext hz

/-- Any two actual order-two lattices are arithmetically equivalent by their
primitive basis map and common full normalized action of identity and inversion. -/
theorem triclinic_same_arithmetic_type (b c : Module.Basis (Fin 3) ℝ E3)
    (hb : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 2)
    (hc : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range c))) = 2) :
    ActualLatticeArithmeticEquiv (Submodule.span ℤ (Set.range b)) (Submodule.span ℤ (Set.range c)) :=
  actual_lattice_arithmetic_equiv_of_same_frame_model _ _ b.equivFun.symm c.equivFun.symm
    _ _ (normalized_primitive_points b) (normalized_primitive_points c)
    (normalized_order2_actions _ _ hb) (normalized_order2_actions _ _ hc)

end Coelestis.SolidState
