import Coelestis.SolidState.PointGroupLifts

/-!
# SS-12 · Signed lifts over the eleven standard rotation images

Two generators suffice for each row. For each of the four sign choices either
a word gives inversion, or a list of words covers the rotation image up to sign.
In the latter case the two inclusions after an explicit orthogonal change of
basis are checked on integer matrices. The two planar changes by 45° and 30°
are split into a planar part and an axial part to keep the checks integral.
This result takes a conjugacy for the rotation image as input.
-/

set_option autoImplicit false
namespace Coelestis.SolidState
open scoped Matrix
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ
local notation "ZM" => Matrix (Fin 3) (Fin 3) ℤ

namespace LiftCheck
private def gens : Fin 11 → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (0, 6)
  | 2 => (3, 5)
  | 3 => (6, 18)
  | 4 => (3, 18)
  | 5 => (4, 16)
  | 6 => (2, 4)
  | 7 => (1, 4)
  | 8 => (1, 2)
  | 9 => (3, 24)
  | _ => (9, 18)

private def words : Fin 11 → List (List Bool)
  | 0 => [[]]
  | 1 => [[], [true]]
  | 2 => [[], [false], [true], [true, false]]
  | 3 => [[], [false], [true], [true, false]]
  | 4 => [[], [false], [true], [true, false], [false, true], [true, true], [false, true, false], [true, true, false]]
  | 5 => [[], [false], [true]]
  | 6 => [[], [false], [true], [true, false], [false, true], [true, true]]
  | 7 => [[], [false], [true], [true, false], [true, true], [true, true, false]]
  | 8 => [[], [false], [true], [false, false], [true, false], [false, true], [false, false, false], [true, false, false], [false, false, true], [true, false, true], [false, false, false, false], [true, false, false, false]]
  | 9 => [[], [false], [true], [true, false], [false, true], [true, true], [false, true, false], [true, true, false], [true, false, true], [false, true, true], [true, true, false, true], [true, false, true, true]]
  | _ => [[], [false], [true], [false, false], [true, false], [false, true], [true, true], [false, false, false], [true, false, false], [false, true, false], [true, true, false], [false, false, true], [false, true, true], [true, true, true], [true, false, false, false], [false, true, false, false], [true, true, false, false], [false, false, true, false], [true, true, true, false], [false, false, false, true], [false, true, true, true], [false, true, false, false, false], [false, false, false, true, false], [false, true, true, true, false]]

private def certificate : Fin 11 → Bool → Bool → Sum (List Bool) (Fin 32 × Fin 5)
  | 0, false, false => Sum.inr (0, 0)
  | 0, false, true => Sum.inl [true]
  | 0, true, false => Sum.inl [false]
  | 0, true, true => Sum.inl [false]
  | 1, false, false => Sum.inr (2, 0)
  | 1, false, true => Sum.inr (3, 0)
  | 1, true, false => Sum.inl [false]
  | 1, true, true => Sum.inl [false]
  | 2, false, false => Sum.inr (5, 0)
  | 2, false, true => Sum.inr (6, 2)
  | 2, true, false => Sum.inr (6, 1)
  | 2, true, true => Sum.inr (6, 0)
  | 3, false, false => Sum.inr (8, 0)
  | 3, false, true => Sum.inr (9, 0)
  | 3, true, false => Sum.inl [true, true, false]
  | 3, true, true => Sum.inl [true, true, false]
  | 4, false, false => Sum.inr (11, 0)
  | 4, false, true => Sum.inr (13, 0)
  | 4, true, false => Sum.inr (12, 0)
  | 4, true, true => Sum.inr (13, 3)
  | 5, false, false => Sum.inr (15, 0)
  | 5, false, true => Sum.inl [true, false]
  | 5, true, false => Sum.inl [true, false]
  | 5, true, true => Sum.inl [false, false, false]
  | 6, false, false => Sum.inr (17, 0)
  | 6, false, true => Sum.inl [true, true, true]
  | 6, true, false => Sum.inr (18, 0)
  | 6, true, true => Sum.inl [true, true, true]
  | 7, false, false => Sum.inr (20, 0)
  | 7, false, true => Sum.inl [true, true, true]
  | 7, true, false => Sum.inr (21, 0)
  | 7, true, true => Sum.inl [true, true, true]
  | 8, false, false => Sum.inr (23, 0)
  | 8, false, true => Sum.inr (24, 0)
  | 8, true, false => Sum.inr (25, 0)
  | 8, true, true => Sum.inr (25, 4)
  | 9, false, false => Sum.inr (27, 0)
  | 9, false, true => Sum.inl [true, true, true]
  | 9, true, false => Sum.inl [true, false, true, false, true, false]
  | 9, true, true => Sum.inl [true, true, true]
  | _, false, false => Sum.inr (29, 0)
  | _, false, true => Sum.inl [true, false, true, false, true, false]
  | _, true, false => Sum.inl [true, false, true, false, true, false]
  | _, true, true => Sum.inr (30, 0)

private def base (i : Fin 11) := cpgIsHex (cpgRotationIndex i)
private def gen (i : Fin 11) (b : Bool) : ZM :=
  cpgNth (cpgHolo (base i)) (if b then (gens i).2 else (gens i).1)

private def eval (X Y : ZM) : List Bool → ZM
  | [] => 1
  | b :: w => cpgMul (if b then Y else X) (eval X Y w)

private def planar (p : Fin 5) : ZM :=
  ![1, !![1,0,0; 0,0,1; 0,1,0], !![0,1,0; 0,0,1; 1,0,0],
    !![1,-1,0; 1,1,0; 0,0,0], !![2,-1,0; 1,1,0; 0,0,0]] p

private def axial (p : Fin 5) : ZM :=
  if p.val < 3 then 0 else !![0,0,0; 0,0,0; 0,0,1]

private def intertwinesB (p : Fin 5) (A B : ZM) : Bool :=
  cpgBEq (cpgMul (planar p) A) (cpgMul B (planar p)) &&
  cpgBEq (cpgMul (axial p) A) (cpgMul B (axial p))

private def valid (i : Fin 11) (u v : Bool) : Bool :=
  let X := if u then -gen i false else gen i false
  let Y := if v then -gen i true else gen i true
  match certificate i u v with
  | .inl w => cpgBEq (eval X Y w) (-1)
  | .inr (j, p) =>
    let L := (words i).map (eval X Y)
    (base i == cpgIsHex j) && (p == 0 || base i == (p == 4)) &&
    ((cpgElems (cpgRotationIndex i)).all fun A => cpgMemB A L || cpgMemB (-A) L) &&
    (L.all fun A => (cpgElems j).any (intertwinesB p A)) &&
    ((cpgElems j).all fun B => L.any fun A => intertwinesB p A B)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private theorem checks : ∀ i : Fin 11, ∀ u v : Bool, valid i u v = true := by
  decide +kernel

private theorem generators : ∀ i : Fin 11, ∀ b : Bool,
    cpgMemB (gen i b) (cpgElems (cpgRotationIndex i)) = true := by
  decide +kernel

private noncomputable def frame (p : Fin 5) : RM :=
  ![1, !![1,0,0; 0,0,1; 0,1,0], !![0,1,0; 0,0,1; 1,0,0],
    !![√2/2,-√2/2,0; √2/2,√2/2,0; 0,0,1],
    !![√3/2,-1/2,0; 1/2,√3/2,0; 0,0,1]] p

private noncomputable def scale (p : Fin 5) : ℝ := ![1,1,1,√2/2,√3/3] p

set_option maxHeartbeats 2000000 in
private theorem frame_orth (p : Fin 5) : frame p ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [frame, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

set_option maxHeartbeats 2000000 in
private theorem frame_basis (p : Fin 5) (b : Bool) (hb : p = 0 ∨ b = (p == 4)) :
    frame p * cpgBasis b =
      cpgBasis b * (scale p • cpgCast (planar p) + cpgCast (axial p)) := by
  rcases hb with rfl | hb
  · simp [frame, planar, axial, scale]
  subst b
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [frame, cpgBasis, cpgHexBasis, planar, axial, scale, cpgCast_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem intertwine (p : Fin 5) (b : Bool) (hb : p = 0 ∨ b = (p == 4))
    (A B : ZM) (h : intertwinesB p A B = true) :
    frame p * cpgEmbed b A * (frame p)ᵀ = cpgEmbed b B := by
  simp only [intertwinesB, Bool.and_eq_true, cpgBEq_iff, cpgMul_eq] at h
  let T := scale p • cpgCast (planar p) + cpgCast (axial p)
  have ht : T * cpgCast A = cpgCast B * T := by
    simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← map_mul, h.1, h.2]
  have hp : frame p * cpgBasis b = cpgBasis b * T := frame_basis p b hb
  have he : frame p * cpgEmbed b A = cpgEmbed b B * frame p := by
    have hc : Function.Injective (fun M : RM => M * cpgBasis b) := by
      intro U V huv
      simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ (cpgBasis_isUnit_det b)] using
        congrArg (fun M : RM => M * (cpgBasis b)⁻¹) huv
    apply hc
    change frame p * cpgEmbed b A * cpgBasis b = cpgEmbed b B * frame p * cpgBasis b
    rw [Matrix.mul_assoc, Matrix.mul_assoc (cpgEmbed b B), hp]
    simp only [cpgEmbed, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (cpgBasis_isUnit_det b),
      Matrix.nonsing_inv_mul_cancel_left _ _ (cpgBasis_isUnit_det b), mul_one]
    rw [← Matrix.mul_assoc, hp, Matrix.mul_assoc, ht]
  have horth : frame p * (frame p)ᵀ = 1 := by
    simpa only [Matrix.mem_orthogonalGroup_iff] using frame_orth p
  rw [he, Matrix.mul_assoc, horth, mul_one]

private theorem mem (k : Fin 32) (R : RM) :
    R ∈ cpgRealSet k ↔ ∃ A ∈ cpgElems k, cpgEmbed (cpgIsHex k) A = R := by
  simp [cpgRealSet, cpgRealFinset]

private theorem embNeg (b : Bool) (A : ZM) : cpgEmbed b (-A) = -cpgEmbed b A := by
  simp only [cpgEmbed, map_neg, mul_neg, neg_mul]

private theorem embMul (b : Bool) (A B : ZM) :
    cpgEmbed b (cpgMul A B) = cpgEmbed b A * cpgEmbed b B := by
  simp only [cpgMul_eq, cpgEmbed, map_mul, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (cpgBasis_isUnit_det b)]

private theorem classify (i : Fin 11) (H : Set RM) (ho : (1 : RM) ∈ H)
    (hm : ∀ R ∈ H, ∀ S ∈ H, R * S ∈ H)
    (hn : ∀ R ∈ H, -R ∉ H)
    (hc : ∀ R ∈ H, R ∈ cpgRealSet (cpgRotationIndex i) ∨ -R ∈ cpgRealSet (cpgRotationIndex i))
    (hl : ∀ R ∈ cpgRealSet (cpgRotationIndex i), R ∈ H ∨ -R ∈ H) :
    ∃ j, CpgConj H (cpgRealSet j) := by
  have pick (b : Bool) : ∃ u : Bool, cpgEmbed (base i)
      (if u then -gen i b else gen i b) ∈ H := by
    rcases hl _ ((mem _ _).mpr ⟨gen i b, (cpgMemB_iff _ _).mp (generators i b), rfl⟩) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, by rw [if_pos rfl, embNeg]; exact h⟩
  obtain ⟨u, hu⟩ := pick false
  obtain ⟨v, hv⟩ := pick true
  let X := if u then -gen i false else gen i false
  let Y := if v then -gen i true else gen i true
  have hw : ∀ w, cpgEmbed (base i) (eval X Y w) ∈ H := by
    intro w
    induction w with
    | nil =>
      simpa only [eval, cpgEmbed, map_one, mul_one,
        Matrix.mul_nonsing_inv _ (cpgBasis_isUnit_det (base i))] using ho
    | cons b w ih =>
      rw [eval, embMul]
      exact hm _ (by cases b; exact hu; exact hv) _ ih
  have h := checks i u v
  unfold valid at h
  cases e : certificate i u v with
  | inl w =>
    simp only [e, cpgBEq_iff] at h
    have hh := hw w
    change eval X Y w = -1 at h
    rw [h, embNeg] at hh
    simp only [cpgEmbed, map_one, mul_one,
      Matrix.mul_nonsing_inv _ (cpgBasis_isUnit_det (base i))] at hh
    exact (hn 1 ho hh).elim
  | inr pair =>
    obtain ⟨j,p⟩ := pair
    let L := (words i).map (eval X Y)
    simp only [e, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, cpgMemB_iff] at h
    obtain ⟨⟨⟨⟨hb, hp⟩, cov⟩, fwd⟩, rev⟩ := h
    have inside : ∀ A ∈ L, cpgEmbed (base i) A ∈ H := by
      intro A hA
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hA
      exact hw w
    have cover (R : RM) (hr : R ∈ cpgRealSet (cpgRotationIndex i)) :
        ∃ A ∈ L, cpgEmbed (base i) A = R ∨ cpgEmbed (base i) A = -R := by
      obtain ⟨A, hA, rfl⟩ := (mem _ _).mp hr
      rcases cov A hA with hA' | hA'
      · exact ⟨A, hA', Or.inl rfl⟩
      · exact ⟨-A, hA', Or.inr (embNeg _ _)⟩
    refine ⟨j, frame p, frame_orth p, ?_⟩
    ext R
    rw [mem, ← hb]
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, ha, hab⟩ := rev B hB
      exact ⟨_, inside A ha, intertwine p (base i) hp A B hab⟩
    · rintro ⟨S, hs, rfl⟩
      have witness : ∃ A ∈ L, cpgEmbed (base i) A = S := by
        rcases hc S hs with hS | hS
        · obtain ⟨A, ha, he | he⟩ := cover S hS
          · exact ⟨A, ha, he⟩
          · exact (hn S hs (he ▸ inside A ha)).elim
        · obtain ⟨A, ha, he | he⟩ := cover (-S) hS
          · exact (hn S hs (he ▸ inside A ha)).elim
          · exact ⟨A, ha, he.trans (neg_neg S)⟩
      obtain ⟨A, ha, rfl⟩ := witness
      obtain ⟨B, hB, hab⟩ := fwd A ha
      exact ⟨B, hB, (intertwine p (base i) hp A B hab).symm⟩
end LiftCheck

/-- Every lift, including the nontrivial signs, is classified once the rotation image is. -/
theorem cpg_classification_of_rotation_image (G : Set RM)
    (hf : G.Finite) (ho : (1 : RM) ∈ G) (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (i : Fin 11) (hr : CpgConj (cpgRotations G) (cpgRealSet (cpgRotationIndex i))) :
    ∃! k : Fin 32, CpgConj G (cpgRealSet k) := by
  by_cases hi : (-1 : RM) ∈ G
  · exact cpg_centric_classification G hm hu hi i hr
  obtain ⟨P, hp, he⟩ := hr
  let f := fun R : RM => P * R * Pᵀ
  have hleft : Pᵀ * P = 1 := by
    simpa only [Matrix.mem_orthogonalGroup_iff'] using hp
  have hright : P * Pᵀ = 1 := by
    simpa only [Matrix.mem_orthogonalGroup_iff] using hp
  have negf (R : RM) : f (-R) = -f R := by simp only [f, mul_neg, neg_mul]
  have inj : Function.Injective f := by
    intro R S h
    have cancel (A : RM) : Pᵀ * f A * P = A := by
      unfold f
      rw [← mul_assoc Pᵀ (P * A), ← mul_assoc Pᵀ P, hleft, one_mul, mul_assoc, hleft, mul_one]
    exact (cancel R).symm.trans ((congrArg (fun A => Pᵀ * A * P) h).trans (cancel S))
  have h1 : (1 : RM) ∈ f '' G := ⟨1, ho, by simpa only [f, mul_one] using hright⟩
  have mul : ∀ R ∈ f '' G, ∀ S ∈ f '' G, R * S ∈ f '' G := by
    rintro _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩
    refine ⟨_, hm R hR S hS, ?_⟩
    have cancel : Pᵀ * (P * (S * Pᵀ)) = S * Pᵀ := by rw [← mul_assoc, hleft, one_mul]
    simp only [f, mul_assoc, cancel]
  have hn : ∀ R ∈ f '' G, -R ∉ f '' G := by
    rintro _ ⟨R, hR, rfl⟩ ⟨S, hS, h⟩
    have hs : S = -R := inj (h.trans (negf R).symm)
    rw [hs] at hS
    rcases cpg_rotation_cover G hu R hR with a | a
    · exact hi ((cpg_rotation_both_iff G hf ho hm hu R a).mp ⟨hR, hS⟩)
    · exact hi ((cpg_rotation_both_iff G hf ho hm hu (-R) a).mp ⟨hS, by rwa [neg_neg]⟩)
  have hc : ∀ R ∈ f '' G, R ∈ cpgRealSet (cpgRotationIndex i) ∨
      -R ∈ cpgRealSet (cpgRotationIndex i) := by
    rw [he]
    rintro _ ⟨R, hR, rfl⟩
    rcases cpg_rotation_cover G hu R hR with a | a
    · exact Or.inl ⟨R, a, rfl⟩
    · exact Or.inr ⟨-R, a, negf R⟩
  have hl : ∀ R ∈ cpgRealSet (cpgRotationIndex i), R ∈ f '' G ∨ -R ∈ f '' G := by
    rw [he]
    rintro _ ⟨R, ⟨_, a | a⟩, rfl⟩
    · exact Or.inl ⟨R, a, rfl⟩
    · exact Or.inr ⟨-R, a, negf R⟩
  obtain ⟨j, Q, hq, hj⟩ := LiftCheck.classify i (f '' G) h1 mul hn hc hl
  have hconj : CpgConj G (cpgRealSet j) := by
    refine ⟨Q * P, (Matrix.orthogonalGroup (Fin 3) ℝ).mul_mem hq hp, ?_⟩
    rw [hj, Set.image_image]
    apply Set.image_congr
    intro R _
    simp only [f, Matrix.transpose_mul, mul_assoc]
  exact ⟨j, hconj, fun _ h => cpg_classification_unique G h hconj⟩

end Coelestis.SolidState
