import Coelestis.SolidState.PointGroupPoles
import Mathlib.Data.Set.Card

/-!
# SS-12 · Orthogonal frames for the ten nontrivial rotation profiles

The polar stabilizer supplies an axial generator. For a dihedral group take
the axis of an element exchanging the poles as the first basis vector.
In the two cubic cases a threefold rotation cycles an orthonormal triple.
The orientation of the transverse plane need not be chosen in advance:
either the generator or its inverse has the listed sense. Integer words
give containment of every listed matrix, and equal orders give equality.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Coelestis.SolidState
open Matrix MulAction
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => Fin 3 → ℝ
namespace Frames
variable {K : Type*} [Group K] [Fintype K]

private def axisOrder : Fin 11 → ℕ := ![1,2,2,4,4,3,3,6,6,2,4]
private def primary : Fin 11 → ℕ := ![0,6,6,20,20,4,4,1,1,6,20]
private def secondary : Fin 11 → ℕ := ![0,0,3,0,3,0,2,0,2,32,32]
private def hex (i : Fin 11) := cpgIsHex (cpgRotationIndex i)
private def matrixAt (i : Fin 11) (j : ℕ) := cpgNth (cpgHolo (hex i)) j

-- false = primary generator, true = secondary generator.
private def words : Fin 11 → List (List Bool)
  | 0 => [[]]
  | 1 => [[], [false]]
  | 2 => [[], [false], [true], [true, false]]
  | 3 => [[], [false], [false, false], [false, false, false]]
  | 4 => [[], [false], [true], [false, false], [true, false], [false, true], [false, false, false], [true, false, false]]
  | 5 => [[], [false], [false, false]]
  | 6 => [[], [false], [true], [false, false], [true, false], [false, true]]
  | 7 => [[], [false], [false, false], [false, false, false], [false, false, false, false], [false, false, false, false, false]]
  | 8 => [[], [false], [true], [false, false], [true, false], [false, true], [false, false, false], [true, false, false], [false, false, true], [true, false, true], [false, false, false, false], [true, false, false, false]]
  | 9 => [[], [false], [true], [true, false], [false, true], [true, true], [false, true, false], [true, true, false], [true, false, true], [false, true, true], [true, true, false, true], [true, false, true, true]]
  | _ => [[], [false], [true], [false, false], [true, false], [false, true], [true, true], [false, false, false], [true, false, false], [true, true, false], [false, false, true], [false, true, true], [true, false, false, false], [true, true, false, false], [false, true, true, false], [false, false, false, true], [true, false, false, true], [false, false, true, true], [false, true, true, false, false], [false, false, true, true, false], [true, false, false, false, true], [true, true, false, false, true], [true, false, false, true, true], [true, false, false, true, true, false]]

private def word (i : Fin 11) : List Bool → Z3
  | [] => 1
  | b :: w => cpgMul (matrixAt i (if b then secondary i else primary i)) (word i w)

set_option maxHeartbeats 16000000 in
private theorem wordCheck : ∀ i : Fin 11,
    cpgOrder (cpgRotationIndex i) = (cpgPoleRows i).1 ∧
    ((cpgElems (cpgRotationIndex i)).all fun A => cpgMemB A ((words i).map (word i))) = true := by
  decide +kernel

private noncomputable def changeBasis (P : M3) (hp : P ∈ orthogonalGroup (Fin 3) ℝ) :
    M3 →* M3 where
  toFun A := P * A * Pᵀ
  map_one' := by rw [mul_one, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hp]
  map_mul' A B := by
    have h (X : M3) : Pᵀ * (P * X) = X := by
      rw [← mul_assoc, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hp, one_mul]
    simp only [mul_assoc, h]

private theorem finish (ρ : K →* M3)
    (i : Fin 11) (hn : Fintype.card K = (cpgPoleRows i).1)
    (P : M3) (hp : P ∈ orthogonalGroup (Fin 3) ℝ)
    (ha : cpgEmbed (hex i) (matrixAt i (primary i)) ∈ Set.range ((changeBasis P hp).comp ρ))
    (hb : cpgEmbed (hex i) (matrixAt i (secondary i)) ∈ Set.range ((changeBasis P hp).comp ρ)) :
    CpgConj (Set.range ρ) (cpgRealSet (cpgRotationIndex i)) := by
  let f := (changeBasis P hp).comp ρ
  have hw (w : List Bool) : cpgEmbed (hex i) (word i w) ∈ Set.range f := by
    induction w with
    | nil =>
      refine ⟨1, ?_⟩
      rw [map_one, word, cpgEmbed, map_one, mul_one, mul_nonsing_inv _ (cpgBasis_isUnit_det _)]
    | cons b w ih =>
      have hg : cpgEmbed (hex i) (matrixAt i (if b then secondary i else primary i)) ∈
          Set.range f := by cases b; exact ha; exact hb
      obtain ⟨g,hg⟩ := hg
      obtain ⟨h,hh⟩ := ih
      refine ⟨g*h, ?_⟩
      rw [map_mul, hg, hh, word, cpgMul_eq]
      simp only [cpgEmbed, map_mul, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ (cpgBasis_isUnit_det _)]
  have sub : cpgRealSet (cpgRotationIndex i) ⊆ Set.range f := by
    rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
    rintro _ ⟨A,hA,rfl⟩
    have ha' := List.mem_toFinset.mp (Finset.mem_coe.mp hA)
    have hm := (cpgMemB_iff _ _).mp (List.all_eq_true.mp (wordCheck i).2 A ha')
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hm
    exact hw w
  refine ⟨P,hp,?_⟩
  rw [← Set.range_comp]
  change cpgRealSet (cpgRotationIndex i) = Set.range f
  refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.finite_range f)
  have h : (Set.range f).ncard ≤ Nat.card K := by
    rw [← Set.image_univ, ← Set.ncard_univ K]
    exact Set.ncard_image_le Set.finite_univ
  rw [Nat.card_eq_fintype_card, hn, ← (wordCheck i).1] at h
  simpa only [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card] using h

private theorem dot_preserved {R : M3} (h : R ∈ orthogonalGroup (Fin 3) ℝ) (u v : V3) :
    (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp h, one_mulVec]

private theorem frame {x y z : V3} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hz : z ⬝ᵥ z = 1) (hxy : x ⬝ᵥ y = 0) (hxz : x ⬝ᵥ z = 0) (hyz : y ⬝ᵥ z = 0) :
    (![x,y,z] : M3) ∈ orthogonalGroup (Fin 3) ℝ := by
  have hyx := (dotProduct_comm y x).trans hxy
  have hzx := (dotProduct_comm z x).trans hxz
  have hzy := (dotProduct_comm z y).trans hyz
  change Matrix.of ![x,y,z] ∈ orthogonalGroup (Fin 3) ℝ
  rw [mem_orthogonalGroup_iff]
  ext i j
  change (![x,y,z] : M3) i ⬝ᵥ (![x,y,z] : M3) j = (1 : M3) i j
  fin_cases i <;> fin_cases j <;>
    simp [hx,hy,hz,hxy,hxz,hyz,hyx,hzx,hzy,Matrix.one_apply]

private noncomputable def block (a b : ℝ) : M3 := !![a,-b,0; b,a,0; 0,0,1]
private noncomputable def co (m : ℕ) : ℝ :=
  if m = 2 then -1 else if m = 3 then -1/2 else if m = 4 then 0 else 1/2
private noncomputable def si (m : ℕ) : ℝ :=
  if m = 2 then 0 else if m = 4 then 1 else √3/2

private theorem embed_of_mul (b : Bool) (A : Z3) (R : M3)
    (h : R * cpgBasis b = cpgBasis b * cpgCast A) : cpgEmbed b A = R := by
  rw [cpgEmbed, ← h, mul_nonsing_inv_cancel_right _ _ (cpgBasis_isUnit_det b)]

private theorem primary_eq (i : Fin 11) (hi : i ≠ 0) :
    cpgEmbed (hex i) (matrixAt i (primary i)) = block (co (axisOrder i)) (si (axisOrder i)) := by
  apply embed_of_mul
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases i <;> first | exact (hi rfl).elim | skip
  all_goals
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [cpgCast_apply, Matrix.mul_apply, Fin.sum_univ_three, block, co, si,
        hex, axisOrder, primary, matrixAt, cpgRotationIndex, cpgIsHex, cpgBasis,
        cpgHexBasis, cpgHolo, cpgNth, Matrix.one_apply] <;> nlinarith

private theorem secondary_eq (i : Fin 11) :
    cpgEmbed (hex i) (matrixAt i (secondary i)) =
      if secondary i = 0 then (1 : M3) else if secondary i = 32 then
        !![0,0,1; 1,0,0; 0,1,0] else !![1,0,0; 0,-1,0; 0,0,-1] := by
  apply embed_of_mul
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [cpgCast_apply, Matrix.mul_apply, Fin.sum_univ_three, hex, secondary, matrixAt,
      cpgRotationIndex, cpgIsHex, cpgBasis, cpgHexBasis, cpgHolo, cpgNth, Matrix.one_apply] <;> ring

private theorem block_form {P R : M3} (hp : P ∈ orthogonalGroup (Fin 3) ℝ)
    (hu : R ∈ orthogonalGroup (Fin 3) ℝ) (hd : R.det = 1) (hz : R *ᵥ P 2 = P 2) :
    ∃ a b : ℝ, changeBasis P hp R = block a b ∧ a^2 + b^2 = 1 := by
  let Q := P * R * Pᵀ
  have hP := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hp
  have hPt := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hp
  have hR := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hu
  have ht : Rᵀ *ᵥ P 2 = P 2 := by
    calc
      _ = Rᵀ *ᵥ (R *ᵥ P 2) := by rw [hz]
      _ = P 2 := by rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hu, one_mulVec]
  have row (A : M3) (h : Aᵀ *ᵥ P 2 = P 2) : (P*A*Pᵀ) 2 = (1 : M3) 2 := by
    have e := congrArg (fun M : M3 => M 2) hP
    change (P*Pᵀ) 2 = _ at e
    rw [mul_apply_eq_vecMul] at e
    rw [mul_apply_eq_vecMul, mul_apply_eq_vecMul, ← mulVec_transpose A (P 2), h]
    exact e
  have hr : Q 2 = (1 : M3) 2 := row R ht
  have hc : Qᵀ 2 = (1 : M3) 2 := by
    simp only [Q, transpose_mul, transpose_transpose, ← mul_assoc]
    exact row Rᵀ (by rw [transpose_transpose, hz])
  have hq : Q * Qᵀ = 1 := by
    have cancel (Y : M3) : Pᵀ * (P * Y) = Y := by rw [← mul_assoc,hPt,one_mul]
    simp only [Q, transpose_mul, transpose_transpose, mul_assoc, cancel]
    rw [← mul_assoc R, hR, one_mul, hP]
  have he : Q.det = 1 := by
    unfold Q
    rw [det_mul, det_mul, hd, mul_one, ← det_mul, hP, det_one]
  have had : Q.adjugate = Qᵀ := by
    calc
      _ = Q.adjugate * (Q * Qᵀ) := by rw [hq, mul_one]
      _ = _ := by rw [← mul_assoc, adjugate_mul, he, one_smul, one_mul]
  have c0 : Q 0 2 = 0 := by simpa [Matrix.one_apply] using congrFun hc 0
  have c1 : Q 1 2 = 0 := by simpa [Matrix.one_apply] using congrFun hc 1
  have e0 : Q 1 1 = Q 0 0 := by
    have h := congrArg (fun A : M3 => A 0 0) had
    simpa [adjugate_fin_three, hr, c1, Matrix.one_apply] using h
  have e1 : Q 0 1 = -Q 1 0 := by
    have h := congrArg (fun A : M3 => A 1 0) had
    simpa [adjugate_fin_three, hr, c1, Matrix.one_apply] using h.symm
  refine ⟨Q 0 0, Q 1 0, ?_, ?_⟩
  · change Q = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, hr, c0, c1, e0, e1, Matrix.one_apply]
  · have h := congrArg (fun A : M3 => A 0 0) hq
    simpa [Matrix.mul_apply, Fin.sum_univ_three, e1, c0, pow_two] using h

private theorem sense {Q : M3} {a b : ℝ} {m : ℕ} (he : Q = block a b)
    (hn : a^2 + b^2 = 1) (ho : orderOf Q = m)
    (hm : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6)
    (hz : ∃ z : ℤ, Q.trace = (z : ℝ)) :
    Q = block (co m) (si m) ∨ Qᵀ = block (co m) (si m) := by
  have htr : Q.trace = a + a + 1 := by simp [he, block, trace_fin_three]
  have hq : Q ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff, he]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  have hd : Q.det = 1 := by simp [he, block, det_fin_three] <;> nlinarith
  have pow := cpg_rotation_powers Q hq hd hz
  have h2 : (Q ^ 2).trace = 2 * (a^2 - b^2) + 1 := by
    simp [he, block, pow_two, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    <;> ring
  have hne : Q ≠ 1 := fun h => by rw [h, orderOf_one] at ho; omega
  have ha : a = co m := by
    rcases hm with rfl | rfl | rfl | rfl
    · have e := pow_orderOf_eq_one Q
      rw [ho] at e
      have hb : b = 0 := by rw [e, trace_one] at h2; norm_num at h2; apply sq_eq_zero_iff.mp; nlinarith
      have h : a ≠ 1 := by
        intro h
        apply hne
        rw [he,h,hb]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [block, Matrix.one_apply]
      norm_num [co]
      rcases sq_eq_one_iff.mp (show a^2 = 1 by nlinarith) with heq | heq
      · contradiction
      · exact heq
    · have e : Q ^ 2 = Qᵀ := by
        have he' : Q ^ 2 * Q = 1 := by
          rw [← pow_succ]
          simpa only [ho] using pow_orderOf_eq_one Q
        exact (inv_eq_left_inv he').symm.trans (inv_eq_right_inv ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp hq))
      rw [e, trace_transpose] at h2
      have ha1 : a ≠ 1 := by
        intro h
        have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith)
        apply hne
        rw [he,h,hb]
        ext i j
        fin_cases i <;> fin_cases j <;> norm_num [block, Matrix.one_apply]
      have e' : (a-1)*(2*a+1) = 0 := by nlinarith
      have h := (mul_eq_zero.mp e').resolve_left (sub_ne_zero.mpr ha1)
      norm_num [co] <;> linarith
    · rcases pow with h | h | h | h | h
      · exact (hne h.2).elim
      · have hv := orderOf_dvd_of_pow_eq_one h.2; rw [ho] at hv; norm_num at hv
      · have hv := orderOf_dvd_of_pow_eq_one h.2; rw [ho] at hv; norm_num at hv
      · norm_num [co] <;> linarith [h.1]
      · have hv := orderOf_dvd_of_pow_eq_one h.2; rw [ho] at hv; norm_num at hv
    · rcases pow with h | h | h | h | h
      · exact (hne h.2).elim
      · have hv := orderOf_dvd_of_pow_eq_one h.2; rw [ho] at hv; norm_num at hv
      · have hv := orderOf_dvd_of_pow_eq_one h.2; rw [ho] at hv; norm_num at hv
      · have hv := orderOf_dvd_of_pow_eq_one h.2; rw [ho] at hv; norm_num at hv
      · norm_num [co] <;> linarith [h.1]
  have hb : b^2 = si m ^ 2 := by
    rw [ha] at hn
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num [co,si] at hn ⊢
    all_goals first
      | nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      | rcases hn with h | h <;> rw [h] <;> norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h | h
  · exact Or.inl (by rw [he,ha,h])
  · right
    rw [he,ha,h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block]

private theorem cb_inj (P : M3) (hp : P ∈ orthogonalGroup (Fin 3) ℝ) :
    Function.Injective (changeBasis P hp) := by
  have h := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hp
  have cancel (A : M3) : Pᵀ * (changeBasis P hp A) * P = A := by
    change Pᵀ * (P * A * Pᵀ) * P = A
    rw [← mul_assoc Pᵀ (P * A), ← mul_assoc Pᵀ P, h, one_mul, mul_assoc, h, mul_one]
  intro A B he
  rw [← cancel A, he, cancel]

private theorem first_mem (ρ : K →* M3) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ) (hd : ∀ g, (ρ g).det = 1)
    (hl : CpgPreservesLattice (Set.range ρ)) (i : Fin 11) (hne : i ≠ 0)
    (P : M3) (hp : P ∈ orthogonalGroup (Fin 3) ℝ)
    (g : K) (ho : orderOf g = axisOrder i) (hz : ρ g *ᵥ P 2 = P 2) :
    cpgEmbed (hex i) (matrixAt i (primary i)) ∈ Set.range ((changeBasis P hp).comp ρ) := by
  let f := (changeBasis P hp).comp ρ
  have hm : axisOrder i = 2 ∨ axisOrder i = 3 ∨ axisOrder i = 4 ∨ axisOrder i = 6 := by
    fin_cases i <;> first | exact (hne rfl).elim | decide
  have hz' : ∃ z : ℤ, (f g).trace = (z : ℝ) := by
    change ∃ z : ℤ, (P * ρ g * Pᵀ).trace = (z : ℝ)
    rw [trace_mul_cycle, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hp, one_mul]
    exact cpg_integral_trace _ hl _ ⟨g,rfl⟩
  have ho' := (orderOf_injective f ((cb_inj P hp).comp hi) g).trans ho
  obtain ⟨a,b,he,hn⟩ := block_form hp (hu g) (hd g) hz
  rw [primary_eq i hne]
  rcases sense he hn ho' hm hz' with h | h
  · exact ⟨g,h⟩
  · refine ⟨g⁻¹, ?_⟩
    have hq : f g ∈ orthogonalGroup (Fin 3) ℝ := by
      have ht : Pᵀ ∈ orthogonalGroup (Fin 3) ℝ := by
        rw [mem_orthogonalGroup_iff, transpose_transpose]
        exact (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hp
      exact (orthogonalGroup (Fin 3) ℝ).mul_mem
        ((orthogonalGroup (Fin 3) ℝ).mul_mem hp (hu g)) ht
    change f g⁻¹ = _
    rw [← h]
    change f g⁻¹ = (f g)ᵀ
    have hl' : f g⁻¹ * f g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    exact (inv_eq_left_inv hl').symm.trans (inv_eq_right_inv ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp hq))

private theorem second_mem (ρ : K →* M3) (i : Fin 11) (x y z : V3)
    (hp : (![x,y,z] : M3) ∈ orthogonalGroup (Fin 3) ℝ)
    (h : secondary i ≠ 0 → ∃ g : K,
      (![ρ g *ᵥ x, ρ g *ᵥ y, ρ g *ᵥ z] : M3) =
        if secondary i = 32 then ![y,z,x] else ![x,-y,-z]) :
    cpgEmbed (hex i) (matrixAt i (secondary i)) ∈ Set.range ((changeBasis _ hp).comp ρ) := by
  change Matrix.of ![x,y,z] ∈ orthogonalGroup (Fin 3) ℝ at hp
  rw [secondary_eq]
  split_ifs with h0 h32
  · exact ⟨1,map_one _⟩
  · obtain ⟨g, he⟩ := h h0
    rw [if_pos h32] at he
    change Matrix.of ![ρ g *ᵥ x, ρ g *ᵥ y, ρ g *ᵥ z] = Matrix.of ![y,z,x] at he
    refine ⟨g, ?_⟩
    let P : M3 := Matrix.of ![x,y,z]
    let B : M3 := !![0,0,1; 1,0,0; 0,1,0]
    change P * ρ g * Pᵀ = B
    have hw : P * (ρ g)ᵀ = Bᵀ * P := by
      unfold P
      rw [cpg_rows_mul, he]
      ext j k
      fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
    apply Matrix.transpose_injective
    rw [transpose_mul, transpose_transpose, transpose_mul, ← mul_assoc, hw, mul_assoc,
      (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hp, mul_one]
  · obtain ⟨g, he⟩ := h h0
    rw [if_neg h32] at he
    change Matrix.of ![ρ g *ᵥ x, ρ g *ᵥ y, ρ g *ᵥ z] = Matrix.of ![x,-y,-z] at he
    refine ⟨g, ?_⟩
    let P : M3 := Matrix.of ![x,y,z]
    let B : M3 := !![1,0,0; 0,-1,0; 0,0,-1]
    change P * ρ g * Pᵀ = B
    have hw : P * (ρ g)ᵀ = Bᵀ * P := by
      unfold P
      rw [cpg_rows_mul, he]
      ext j k
      fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
    apply Matrix.transpose_injective
    rw [transpose_mul, transpose_transpose, transpose_mul, ← mul_assoc, hw, mul_assoc,
      (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hp, mul_one]

private theorem unit_perp (z : V3) (hz : z ⬝ᵥ z = 1) :
    ∃ x : V3, x ⬝ᵥ x = 1 ∧ z ⬝ᵥ x = 0 := by
  obtain ⟨u,hu,hu0⟩ := cpg_transverse z hz
  have hpos : 0 < u ⬝ᵥ u := by
    refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp hu0))
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  refine ⟨(√(u ⬝ᵥ u))⁻¹ • u, ?_, by simp [dotProduct_smul,hu]⟩
  have hs := Real.sqrt_pos.mpr hpos
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  field_simp <;> nlinarith [Real.sq_sqrt hpos.le]

private theorem flipped_axis {R : M3} (h : R ∈ orthogonalGroup (Fin 3) ℝ)
    (hd : R.det = 1) (z : V3) (hne : z ≠ -z) (he : R *ᵥ z = -z) :
    ∃ x : V3, x ⬝ᵥ x = 1 ∧ z ⬝ᵥ x = 0 ∧ R *ᵥ x = x := by
  obtain ⟨x,_,hx⟩ := cpg_two_poles R h hd (by intro e; rw [e,one_mulVec] at he; contradiction)
  obtain ⟨hx1,hfx⟩ := (hx x).mpr (.inl rfl)
  have hdot := dot_preserved h z x
  rw [he,hfx,neg_dotProduct] at hdot
  exact ⟨x,hx1,by linarith,hfx⟩

private theorem axial (ρ : K →* M3) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ) (hd : ∀ g, (ρ g).det = 1)
    (hl : CpgPreservesLattice (Set.range ρ)) (i : Fin 11) (hne : i ≠ 0)
    (hn : Fintype.card K = (cpgPoleRows i).1) (z : V3) (hz : z ⬝ᵥ z = 1)
    (hnz : z ≠ -z) (g : K) (ho : orderOf g = axisOrder i) (hgz : ρ g *ᵥ z = z)
    (hnot : secondary i ≠ 32) (hs : secondary i ≠ 0 → ∃ h, ρ h *ᵥ z = -z) :
    CpgConj (Set.range ρ) (cpgRealSet (cpgRotationIndex i)) := by
  have chooseX : ∃ x : V3, x ⬝ᵥ x = 1 ∧ z ⬝ᵥ x = 0 ∧
      (secondary i ≠ 0 → ∃ h, ρ h *ᵥ z = -z ∧ ρ h *ᵥ x = x) := by
    by_cases h0 : secondary i = 0
    · obtain ⟨x,hx,hzx⟩ := unit_perp z hz
      exact ⟨x,hx,hzx,fun h => (h h0).elim⟩
    · obtain ⟨h,he⟩ := hs h0
      obtain ⟨x,hx,hzx,hfx⟩ := flipped_axis (hu h) (hd h) z hnz he
      exact ⟨x,hx,hzx,fun _ => ⟨h,he,hfx⟩⟩
  obtain ⟨x,hx,hzx,hflip⟩ := chooseX
  let y := z ⨯₃ x
  have hy : y ⬝ᵥ y = 1 := by simp only [y,cross_dot_cross,hz,hx,hzx,zero_mul,sub_zero,one_mul]
  have hp := frame hx hy hz (dot_cross_self z x) ((dotProduct_comm x z).trans hzx)
    ((dotProduct_comm y z).trans (dot_self_cross z x))
  refine finish ρ i hn _ hp (first_mem ρ hi hu hd hl i hne _ hp g ho hgz)
    (second_mem ρ i x y z hp ?_)
  intro h0
  obtain ⟨h,he,hfx⟩ := hflip h0
  have hfy : ρ h *ᵥ y = -y := by
    unfold y
    rw [cpg_cross_transport _ (hd h) (hu h), he, hfx, map_neg, LinearMap.neg_apply]
  exact ⟨h, by rw [if_neg hnot, hfx, hfy, he]⟩

section Counts
open Fintype
variable {X : Type*} [Fintype X] [MulAction K X]
  [Fintype (Quotient (orbitRel K X))] [∀ x : X, Fintype (stabilizer K x)]

private theorem pole_exists (m : ℕ) (h : 0 < cpgOrbitCount K X m) :
    ∃ x : X, card (stabilizer K x) = m := by
  classical
  simp only [cpgOrbitCount, Finset.sum_boole, Nat.cast_id, Finset.card_pos] at h
  obtain ⟨w,hw⟩ := h
  exact ⟨w.out, (Finset.mem_filter.mp hw).2⟩

private theorem counted (x : X) (m : ℕ) (hx : card (stabilizer K x) = m) :
    card (stabilizer K (Quotient.mk (orbitRel K X) x).out) = m := by
  have he : orbitRel K X (Quotient.mk (orbitRel K X) x).out x :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (orbitRel K X) x))
  exact (card_congr (stabilizerEquivStabilizerOfOrbitRel he).toEquiv).trans hx

private theorem occurs (x : X) (m : ℕ) (hx : card (stabilizer K x) = m) :
    0 < cpgOrbitCount K X m := by
  classical
  simp only [cpgOrbitCount, Finset.sum_boole, Nat.cast_id, Finset.card_pos]
  exact ⟨Quotient.mk _ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, counted x m hx⟩⟩

private theorem same_orbit (x y : X) (m : ℕ) (hx : card (stabilizer K x) = m)
    (hy : card (stabilizer K y) = m) (hc : cpgOrbitCount K X m = 1) :
    y ∈ orbit K x := by
  classical
  simp only [cpgOrbitCount, Finset.sum_boole, Nat.cast_id] at hc
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have eq (a : X) (ha : card (stabilizer K a) = m) : Quotient.mk (orbitRel K X) a = w := by
    apply Finset.mem_singleton.mp
    rw [← hw]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, counted a m ha⟩
  exact Quotient.exact ((eq y hy).trans (eq x hx).symm)
end Counts

private theorem unit_ne_neg (v : V3) (h : v ⬝ᵥ v = 1) : v ≠ -v := by
  intro he
  have hh := congrArg (fun w => v ⬝ᵥ w) he
  simp only [dotProduct_neg, h] at hh
  norm_num at hh

private theorem fixed_pair (ρ : K →* M3) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ) (hd : ∀ g, (ρ g).det = 1)
    {g : K} (hne : g ≠ 1) {z x : V3} (hz : z ⬝ᵥ z = 1) (hx : x ⬝ᵥ x = 1)
    (hg : ρ g *ᵥ z = z) (hh : ρ g *ᵥ x = x) : x = z ∨ x = -z := by
  obtain ⟨v,_,he⟩ := cpg_two_poles _ (hu g) (hd g)
    (fun h => hne (hi (h.trans (map_one ρ).symm)))
  rcases (he z).mp ⟨hz,hg⟩ with rfl | rfl <;>
    rcases (he x).mp ⟨hx,hh⟩ with rfl | rfl <;> simp

section Orbit
open Fintype
variable {ρ : K →* M3} [Fintype (cpgPoleSet ρ)] [MulAction K (cpgPoleSet ρ)]
  [Fintype (Quotient (orbitRel K (cpgPoleSet ρ)))]
  [∀ x : cpgPoleSet ρ, Fintype (stabilizer K x)]

private theorem pole_gen (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ) (hd : ∀ g, (ρ g).det = 1)
    (ha : ∀ (g : K) (x : cpgPoleSet ρ), (g • x).val = ρ g *ᵥ x.val)
    (z : cpgPoleSet ρ) :
    ∃ g : K, ρ g *ᵥ z.val = z.val ∧ orderOf g = card (stabilizer K z) := by
  have hc : IsCyclic (stabilizer K z) := by
    refine cpg_axis_cyclic (ρ.comp (stabilizer K z).subtype) (hi.comp Subtype.val_injective)
      (fun g => hu g.val) (fun g => hd g.val) z.val z.property.1 ?_
    intro g
    exact (ha g.val z).symm.trans (congrArg Subtype.val (mem_stabilizer_iff.mp g.property))
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  exact ⟨g.val, (ha g.val z).symm.trans (congrArg Subtype.val (mem_stabilizer_iff.mp g.property)),
    (orderOf_injective (stabilizer K z).subtype Subtype.val_injective g).trans
      (hg.trans Nat.card_eq_fintype_card)⟩

private theorem size_orbit (z : cpgPoleSet ρ) (n : ℕ)
    (h : card K = n * card (stabilizer K z)) :
    (orbit K z).ncard = n := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos
    ((card_orbit_mul_card_stabilizer_eq_card_group K z).trans h)

private theorem flip_of_two (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ) (hd : ∀ g, (ρ g).det = 1)
    (ha : ∀ (g : K) (x : cpgPoleSet ρ), (g • x).val = ρ g *ᵥ x.val)
    (z : cpgPoleSet ρ) (hsize : (orbit K z).ncard = 2) : ∃ g, ρ g *ᵥ z.val = -z.val := by
  classical
  obtain ⟨a,b,hab,he⟩ := Set.ncard_eq_two.mp hsize
  have hz : z ∈ orbit K z := mem_orbit_self z
  have hv : ∃ v ∈ orbit K z, v ≠ z := by
    rw [he]
    by_cases h : a = z
    · exact ⟨b,by simp,by rw [← h]; exact hab.symm⟩
    · exact ⟨a,by simp,h⟩
  obtain ⟨v,hv,hvz⟩ := hv
  obtain ⟨g,hg,hfix⟩ := z.property.2
  have hgz : g • z = z := Subtype.ext ((ha g z).trans hfix)
  have hgv : g • v = v := by
    have hm := mem_orbit_of_mem_orbit g hv
    have hn : g • v ≠ z := fun h => hvz (smul_left_cancel g (h.trans hgz.symm))
    rw [he] at hm hv hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm hv hz
    grind
  have hv' := fixed_pair ρ hi hu hd hg z.property.1 v.property.1 hfix
    ((ha g v).symm.trans (congrArg Subtype.val hgv))
  obtain ⟨k,hk⟩ := mem_orbit_iff.mp hv
  exact ⟨k, (ha k z).symm.trans ((congrArg Subtype.val hk).trans
    (hv'.resolve_left (fun h => hvz (Subtype.ext h))))⟩

private theorem orbit_axes (ha : ∀ (g : K) (x : cpgPoleSet ρ), (g • x).val = ρ g *ᵥ x.val)
    (z : cpgPoleSet ρ) (hc : cpgOrbitCount K (cpgPoleSet ρ) (card (stabilizer K z)) = 1) :
    ∃ g, ρ g *ᵥ z.val = -z.val := by
  obtain ⟨g,hg,hfix⟩ := z.property.2
  let w : cpgPoleSet ρ :=
    ⟨-z.val, by simp [z.property.1], g, hg, by
      change ρ g *ᵥ (-z.val) = -z.val
      rw [mulVec_neg, hfix]⟩
  have he : stabilizer K w = stabilizer K z := by
    apply Subgroup.ext
    intro k
    simp only [mem_stabilizer_iff, Subtype.ext_iff, ha]
    change ρ k *ᵥ (-z.val) = -z.val ↔ ρ k *ᵥ z.val = z.val
    rw [mulVec_neg, neg_inj]
  have he' : card (stabilizer K w) = card (stabilizer K z) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, he]
  obtain ⟨k,hk⟩ := mem_orbit_iff.mp (same_orbit z w _ rfl he' hc)
  exact ⟨k,(ha k z).symm.trans (congrArg Subtype.val hk)⟩

-- In the tetrahedral row an element reversing the chosen pole has a fixed
-- axis of its own. Its stabilizer cannot have order three.
private theorem transverse_in_orbit (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ) (hd : ∀ g, (ρ g).det = 1)
    (ha : ∀ (g : K) (x : cpgPoleSet ρ), (g • x).val = ρ g *ᵥ x.val)
    (z : cpgPoleSet ρ) (hs : card (stabilizer K z) = 2)
    (hc : cpgOrbitCount K (cpgPoleSet ρ) 2 = 1)
    (h4 : cpgOrbitCount K (cpgPoleSet ρ) 4 = 0)
    (h6 : cpgOrbitCount K (cpgPoleSet ρ) 6 = 0)
    (hl : CpgPreservesLattice (Set.range ρ))
    (a : K) (he : ρ a *ᵥ z.val = -z.val) :
    ∃ w ∈ orbit K z, z.val ⬝ᵥ w.val = 0 := by
  have hn := unit_ne_neg _ z.property.1
  obtain ⟨x,hx,hperp,hfix⟩ := flipped_axis (hu a) (hd a) z.val hn he
  have hne : a ≠ 1 := by intro h; rw [h,map_one,one_mulVec] at he; contradiction
  let w : cpgPoleSet ρ := ⟨x,hx,a,hne,hfix⟩
  let b : stabilizer K w := ⟨a,mem_stabilizer_iff.mpr (Subtype.ext ((ha a w).trans hfix))⟩
  have hnt : 1 < card (stabilizer K w) :=
    Fintype.one_lt_card_iff.mpr ⟨b,1,fun h => hne (congrArg Subtype.val h)⟩
  have hv : card (stabilizer K w) = 2 ∨ card (stabilizer K w) = 3 ∨
      card (stabilizer K w) = 4 ∨ card (stabilizer K w) = 6 := by
    let f := ρ.comp (stabilizer K w).subtype
    have hj : Function.Injective f := hi.comp Subtype.val_injective
    have hf : CpgPreservesLattice (Set.range f) := by
      obtain ⟨B,hB,h⟩ := hl
      refine ⟨B,hB,?_⟩
      rintro _ ⟨r,rfl⟩
      exact h _ ⟨r.val,rfl⟩
    refine cpg_cyclic_order f hj (fun r => hu r.val) (fun r => hd r.val) hf
      (cpg_axis_cyclic f hj (fun r => hu r.val) (fun r => hd r.val) x hx ?_) hnt
    intro r
    exact (ha r.val w).symm.trans (congrArg Subtype.val (mem_stabilizer_iff.mp r.property))
  rcases hv with h | h | h | h
  · exact ⟨w,same_orbit z w 2 hs h hc,hperp⟩
  · have hb : b ^ 3 = 1 :=
      (congrArg (fun n : ℕ => b ^ n) h).symm.trans pow_card_eq_one
    have h3 : a ^ 3 = 1 := by
      have heq := congrArg (stabilizer K w).subtype hb
      rw [map_pow, map_one] at heq
      exact heq
    have h' : ρ (a ^ 3) *ᵥ z.val = -z.val := by
      rw [map_pow, pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, he,
        mulVec_neg, he, neg_neg]
      exact he
    rw [h3,map_one,one_mulVec] at h'
    contradiction
  · have := occurs w 4 h; omega
  · have := occurs w 6 h; omega

private theorem cubic (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ) (hd : ∀ g, (ρ g).det = 1)
    (hl : CpgPreservesLattice (Set.range ρ))
    (ha : ∀ (g : K) (x : cpgPoleSet ρ), (g • x).val = ρ g *ᵥ x.val)
    (i : Fin 11) (hi0 : i ≠ 0) (hn : card K = (cpgPoleRows i).1)
    (z : cpgPoleSet ρ) (hs : card (stabilizer K z) = axisOrder i)
    (hsize : (orbit K z).ncard = 6)
    (hc : cpgOrbitCount K (cpgPoleSet ρ) (card (stabilizer K z)) = 1)
    (h3 : 0 < cpgOrbitCount K (cpgPoleSet ρ) 3)
    (hcase : (axisOrder i = 2 ∧ cpgOrbitCount K (cpgPoleSet ρ) 4 = 0 ∧
       cpgOrbitCount K (cpgPoleSet ρ) 6 = 0) ∨ axisOrder i = 4)
    (hsec : secondary i = 32) :
    CpgConj (Set.range ρ) (cpgRealSet (cpgRotationIndex i)) := by
  classical
  obtain ⟨r,hr,hro⟩ := pole_gen hi hu hd ha z
  obtain ⟨a,hrev⟩ := orbit_axes ha z hc
  obtain ⟨v,hv⟩ := pole_exists 3 h3
  obtain ⟨g,_,hgo⟩ := pole_gen hi hu hd ha v
  rw [hv] at hgo
  have hg3 : g ^ 3 = 1 := by simpa only [hgo] using pow_orderOf_eq_one g
  let x := g • z
  let y := g • x
  have gz : ρ g *ᵥ z.val = x.val := (ha g z).symm
  have gx : ρ g *ᵥ x.val = y.val := (ha g x).symm
  have gy : ρ g *ᵥ y.val = z.val := by
    rw [← ha]
    change (g • g • g • z).val = _
    rw [← mul_smul, ← mul_smul, ← pow_two, ← pow_succ, hg3, one_smul]
  have nz := unit_ne_neg _ z.property.1
  have nx := unit_ne_neg _ x.property.1
  have ny := unit_ne_neg _ y.property.1
  have xz : x.val ≠ z.val := by
    intro e
    let a' : stabilizer K z := ⟨g,mem_stabilizer_iff.mpr (Subtype.ext e)⟩
    have hdiv := orderOf_dvd_card (x := a')
    have ht : orderOf a' = 3 := (orderOf_injective (stabilizer K z).subtype
      Subtype.val_injective a').symm.trans hgo
    rw [ht,hs] at hdiv
    rcases hcase with h | h
    · rw [h.1] at hdiv; norm_num at hdiv
    · rw [h] at hdiv; norm_num at hdiv
  have xn : x.val ≠ -z.val := by
    intro e
    have ey : y.val = z.val := by rw [← gx, e, mulVec_neg, gz, e, neg_neg]
    exact xz (gz.symm.trans (by rw [← ey, gy, ey]))
  have yx : y.val ≠ x.val := by
    intro e
    exact xz (e.symm.trans (gx.symm.trans (by rw [← e, gy])))
  have ynx : y.val ≠ -x.val := by
    intro e
    have h : z.val = -y.val := by
      calc
        _ = ρ g *ᵥ y.val := gy.symm
        _ = ρ g *ᵥ (-x.val) := congrArg (fun u : V3 => ρ g *ᵥ u) e
        _ = _ := by rw [mulVec_neg, gx]
    exact xz (by rw [h,e,neg_neg])
  have yz : y.val ≠ z.val := by
    intro e
    exact xz (gz.symm.trans (by rw [← e,gy,e]))
  have ynz : y.val ≠ -z.val := by
    intro e
    have h : z.val = -x.val := by rw [← gy,e,mulVec_neg,gz]
    exact xn (by rw [h,neg_neg])
  let S := (fun w : cpgPoleSet ρ => w.val) '' orbit K z
  have hS : S.ncard = 6 :=
    (Set.ncard_image_of_injective (orbit K z) (f := fun w : cpgPoleSet ρ => w.val)
      Subtype.val_injective).trans hsize
  have zm : z.val ∈ S := ⟨z,mem_orbit_self z,rfl⟩
  have nm : -z.val ∈ S := ⟨a • z,mem_orbit z a,(ha a z).trans hrev⟩
  have act (w : V3) (hw : w ∈ S) (k : K) : ρ k *ᵥ w ∈ S := by
    obtain ⟨p,hp,rfl⟩ := hw
    exact ⟨_,mem_orbit_of_mem_orbit k hp,ha k p⟩
  have xm : x.val ∈ S := gz ▸ act _ zm g
  have ym : y.val ∈ S := gx ▸ act _ xm g
  have xnm : -x.val ∈ S := by simpa only [mulVec_neg,gz] using act _ nm g
  have ynm : -y.val ∈ S := by simpa only [mulVec_neg,gx] using act _ xnm g
  have all : ({y.val,-y.val,x.val,-x.val,z.val,-z.val} : Set (V3)) = S := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ ((Set.toFinite (orbit K z)).image _)
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨ym,ynm,xm,xnm,zm,nm⟩
    · rw [hS]
      have hxy : -y.val ≠ x.val := fun h => ynx (neg_eq_iff_eq_neg.mp h)
      have hyz : -y.val ≠ z.val := fun h => ynz (neg_eq_iff_eq_neg.mp h)
      have hxz : -x.val ≠ z.val := fun h => xn (neg_eq_iff_eq_neg.mp h)
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_insert_of_notMem, Set.ncard_pair nz] <;>
        simp [ny,yx,ynx,yz,ynz,nx,xz,xn,hxy,hyz,hxz,neg_eq_iff_eq_neg]
  have list (w : V3) (hw : w ∈ S) :
      w = y.val ∨ w = -y.val ∨ w = x.val ∨ w = -x.val ∨ w = z.val ∨ w = -z.val := by
    rw [← all] at hw
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hw
  have dxy := dot_preserved (hu g) z.val x.val
  rw [gz,gx] at dxy
  have dyz := dot_preserved (hu g) x.val y.val
  rw [gx,gy,dxy] at dyz
  have dzy := (dotProduct_comm z.val y.val).trans dyz
  have perp : z.val ⬝ᵥ x.val = 0 := by
    rcases hcase with ⟨h2,h4,h6⟩ | h4
    · have hst := hs.trans h2
      rw [hst] at hc
      obtain ⟨w,hw,hw0⟩ := transverse_in_orbit hi hu hd ha z hst hc h4 h6 hl a hrev
      rcases list w.val ⟨w,hw,rfl⟩ with e | e | e | e | e | e <;>
        rw [e] at hw0 <;>
        (try simp only [dotProduct_neg, dzy, z.property.1] at hw0) <;> linarith only [hw0]
    · by_contra h
      have move (w : V3) (hw : w ∈ S) (e : z.val ⬝ᵥ w = z.val ⬝ᵥ x.val)
          (h1 : w ≠ z.val) (h2 : w ≠ -z.val) :
          ρ r *ᵥ w = x.val ∨ ρ r *ᵥ w = y.val := by
        have hd' := dot_preserved (hu r) z.val w
        rw [hr,e] at hd'
        have hinj : Function.Injective (fun v => ρ r *ᵥ v) := by
          intro u v he
          simpa only [mulVec_mulVec,(mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (hu r),one_mulVec] using
            congrArg (fun a => (ρ r)ᵀ *ᵥ a) he
        rcases list _ (act _ hw r) with t | t | t | t | t | t
        · exact .inr t
        · rw [t, dotProduct_neg, dzy] at hd'
          exact (h (by linarith only [hd'])).elim
        · exact .inl t
        · rw [t, dotProduct_neg] at hd'
          exact (h (by linarith only [hd'])).elim
        · exact (h1 (hinj (t.trans hr.symm))).elim
        · have ht : ρ r *ᵥ w = ρ r *ᵥ (-z.val) := by rwa [mulVec_neg, hr]
          exact (h2 (hinj ht)).elim
      rw [hs,h4] at hro
      have nr : r ≠ 1 := by intro e; rw [e,orderOf_one] at hro; contradiction
      have nr2 : r ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by rw [hro]; decide)
      have rx := (move _ xm rfl xz xn).resolve_left (fun hx =>
        (fixed_pair ρ hi hu hd nr z.property.1 x.property.1 hr hx).elim xz xn)
      have ry := (move _ ym dzy yz ynz).resolve_right (fun hy =>
        (fixed_pair ρ hi hu hd nr z.property.1 y.property.1 hr hy).elim yz ynz)
      exact (fixed_pair ρ hi hu hd nr2 z.property.1 x.property.1
        (by rw [pow_two,map_mul,← mulVec_mulVec,hr,hr])
        (by rw [pow_two,map_mul,← mulVec_mulVec,rx,ry])).elim xz xn
  have hp := frame x.property.1 y.property.1 z.property.1 (dxy.trans perp)
    ((dotProduct_comm _ _).trans perp) (dyz.trans perp)
  exact finish ρ i hn _ hp (first_mem ρ hi hu hd hl i hi0 _ hp r (hro.trans hs) hr)
    (second_mem ρ i _ _ _ hp (fun _ => ⟨g,by rw [if_pos hsec,gx,gy,gz]⟩))
end Orbit

private def countAt (a b c d m : ℕ) :=
  if m = 2 then a else if m = 3 then b else if m = 4 then c else d

-- This table only arranges the already derived orbit profiles by geometric case.
private theorem profiles : ∀ i : Fin 11, i ≠ 0 →
    let row := cpgPoleRows i
    let m := axisOrder i
    let n := row.1
    let a := row.2.1
    let b := row.2.2.1
    let c := row.2.2.2.1
    let d := row.2.2.2.2
    (m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) ∧ 0 < countAt a b c d m ∧
      ((secondary i ≠ 32 ∧ (secondary i ≠ 0 → n = 2*m)) ∨
       (secondary i = 32 ∧ n = 6*m ∧ countAt a b c d m = 1 ∧ 0 < b ∧
        ((m = 2 ∧ c = 0 ∧ d = 0) ∨ m = 4))) := by
  decide +kernel

end Frames
open Frames

/-- Orthogonal conjugacy for each rotation profile. In the two cubic rows the
orbit of the distinguished pole gives the six signed coordinate vectors. -/
theorem cpg_rotation_frame {K : Type*} [Group K] [Fintype K] (ρ : K →* M3)
    (hi : Function.Injective ρ) (hu : ∀ g, ρ g ∈ orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ))
    (i : Fin 11) (hr : CpgHasPoleRow ρ i) :
    CpgConj (Set.range ρ) (cpgRealSet (cpgRotationIndex i)) := by
  classical
  by_cases h0 : i = 0
  · subst i; exact cpg_trivial_rotation_frame ρ hr
  obtain ⟨ft,act,fq,fs,ha,hrow⟩ := hr
  letI := ft
  letI := act
  letI := fq
  letI := fs
  have hn : Fintype.card K = (cpgPoleRows i).1 := (congrArg Prod.fst hrow).symm
  have ht := profiles i h0
  simp only [hrow] at ht
  obtain ⟨hm,hpos,hcases⟩ := ht
  have key : countAt (cpgOrbitCount K (cpgPoleSet ρ) 2) (cpgOrbitCount K (cpgPoleSet ρ) 3)
      (cpgOrbitCount K (cpgPoleSet ρ) 4) (cpgOrbitCount K (cpgPoleSet ρ) 6) (axisOrder i) =
      cpgOrbitCount K (cpgPoleSet ρ) (axisOrder i) := by
    rcases hm with h | h | h | h <;> simp [countAt,h]
  rw [key] at hpos hcases
  obtain ⟨z,hs⟩ := pole_exists _ hpos
  rcases hcases with ⟨hnot,hn2⟩ | ⟨hsec,hn6,hc,h3,hcase⟩
  · obtain ⟨g,hg,ho⟩ := pole_gen hi hu hd ha z
    refine axial ρ hi hu hd hl i h0 hn z.val z.property.1 (unit_ne_neg _ z.property.1)
      g (ho.trans hs) hg hnot ?_
    intro h
    exact flip_of_two hi hu hd ha z (size_orbit z 2 (by rw [hs]; exact hn2 h))
  · exact cubic hi hu hd hl ha i h0 hn z hs (size_orbit z 6 (by rw [hs]; exact hn6))
      (by rw [hs]; exact hc) h3 hcase hsec

/-- The 32 crystal classes: existence by rotation reduction, explicit frames and
signed lifts, uniqueness by the determinant-trace signatures of the representatives. -/
theorem cpg_classification (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) (hFinite : G.Finite)
    (hOne : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ G) (hMul : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hOrth : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hLattice : CpgPreservesLattice G) :
    ∃! k : Fin 32, CpgConj G (cpgRealSet k) := by
  obtain ⟨H,ft,he,i,hr⟩ := cpg_rotation_table G hFinite hOne hMul hOrth hLattice
  letI := ft
  let ρ := (Matrix.orthogonalGroup (Fin 3) ℝ).subtype.comp H.subtype
  have hj : Function.Injective ρ := by
    intro g h e
    exact Subtype.ext (Subtype.ext e)
  have hd (g : H) : (ρ g).det = 1 := by
    have hg : ρ g ∈ Set.range ρ := ⟨g,rfl⟩
    rw [he] at hg
    exact hg.1
  have hl : CpgPreservesLattice (Set.range ρ) := by
    rw [he]
    exact (cpg_rotation_reduction G hFinite hOne hMul hOrth hLattice).2.2.2.2
  apply cpg_classification_of_rotation_image G hFinite hOne hMul hOrth i
  rw [← he]
  exact cpg_rotation_frame ρ hj (fun g => g.val.property) hd hl i hr

end Coelestis.SolidState
