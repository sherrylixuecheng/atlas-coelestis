import Mathlib.Data.Set.Finite.Lattice
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Complex.Basic
import Coelestis.SolidState.PointGroupRestriction
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# SS-12 · Poles of a proper rotation

In odd dimension one is an eigenvalue. Two independent fixed vectors would
give a third fixed vector by the cross product, forcing the identity.
A nonidentity rotation in three dimensions has exactly one pair of antipodal
fixed points on the unit sphere.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Coelestis.SolidState
open Matrix
local notation "RM" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V3" => Fin 3 → ℝ

theorem cpg_rows_mul (R : RM) (u v w : V3) :
    Matrix.of ![u,v,w] * Rᵀ = Matrix.of ![R *ᵥ u, R *ᵥ v, R *ᵥ w] := by
  funext i
  rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_transpose]
  fin_cases i <;> rfl

theorem cpg_cross_transport (R : RM) (hd : R.det = 1)
    (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v w : V3) :
    R *ᵥ (v ⨯₃ w) = (R *ᵥ v) ⨯₃ (R *ᵥ w) := by
  have h (u : V3) : u ⬝ᵥ (Rᵀ *ᵥ ((R *ᵥ v) ⨯₃ (R *ᵥ w)) - v ⨯₃ w) = 0 := by
    have hm := congrArg (fun M : RM => M.det) (cpg_rows_mul R u v w)
    rw [det_mul, det_transpose, hd, mul_one] at hm
    rw [dotProduct_sub, dotProduct_mulVec, vecMul_transpose, triple_product_eq_det,
      triple_product_eq_det]
    change (Matrix.of ![R *ᵥ u, R *ᵥ v, R *ᵥ w]).det - (Matrix.of ![u,v,w]).det = 0
    rw [hm, sub_self]
  have he := sub_eq_zero.mp (dotProduct_self_eq_zero.mp
    (h (Rᵀ *ᵥ ((R *ᵥ v) ⨯₃ (R *ᵥ w)) - v ⨯₃ w)))
  rw [← he, mulVec_mulVec, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hu, one_mulVec]

private theorem parallel_fixed (R : RM) (hd : R.det = 1)
    (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hne : R ≠ 1)
    (v w : V3) (hv : R *ᵥ v = v) (hw : R *ᵥ w = w) :
    v ⨯₃ w = 0 := by
  by_contra h
  let T : RM := Matrix.of ![v ⨯₃ w, v, w]
  have ht : IsUnit T.det := by
    change IsUnit (Matrix.det ![v ⨯₃ w, v, w])
    rw [← triple_product_eq_det, isUnit_iff_ne_zero]
    exact mt dotProduct_self_eq_zero.mp h
  have he : T * Rᵀ = T := by
    unfold T
    rw [cpg_rows_mul, cpg_cross_transport R hd hu v w, hv, hw]
  have hc := congrArg (fun M : RM => T⁻¹ * M) he
  change T⁻¹ * (T * Rᵀ) = T⁻¹ * T at hc
  rw [← mul_assoc, nonsing_inv_mul T ht, one_mul] at hc
  exact hne (by simpa using congrArg Matrix.transpose hc)

/-- Every nonidentity proper rotation fixes exactly the two unit vectors on its axis. -/
theorem cpg_two_poles (R : RM) (hu : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : R.det = 1) (hne : R ≠ 1) :
    ∃ v : V3, v ≠ -v ∧ ∀ w : V3, (w ⬝ᵥ w = 1 ∧ R *ᵥ w = w) ↔ w = v ∨ w = -v := by
  have hz : (R - 1).det = 0 := by
    have he : R * (R - 1)ᵀ = -(R - 1) := by
      rw [transpose_sub, transpose_one, mul_sub, (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hu, mul_one, neg_sub]
    have ha := congrArg Matrix.det he
    rw [det_mul, hd, one_mul, det_transpose, det_neg] at ha
    norm_num at ha <;> linarith
  obtain ⟨u, hu0, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at he
  have hpos : 0 < u ⬝ᵥ u := by
    refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp hu0))
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  let v := (√(u ⬝ᵥ u))⁻¹ • u
  have hv : R *ᵥ v = v := by simp only [v, mulVec_smul, he]
  have hvv : v ⬝ᵥ v = 1 := by
    have hs := Real.sqrt_pos.mpr hpos
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp <;> nlinarith [Real.sq_sqrt hpos.le]
  refine ⟨v, ?_, ?_⟩
  · intro h
    have hx := congrArg (fun w => v ⬝ᵥ w) h
    simp only [dotProduct_neg, hvv] at hx
    norm_num at hx
  · intro w
    constructor
    · rintro ⟨hww, hw⟩
      have hc := parallel_fixed R hd hu hne v w hv hw
      have hp := cross_cross_eq_smul_sub_smul v w v
      rw [hc, map_zero, LinearMap.zero_apply, hvv, one_smul] at hp
      have heq := sub_eq_zero.mp hp.symm
      have ht : (w ⬝ᵥ v) ^ 2 = 1 := by
        calc
          _ = ((w ⬝ᵥ v) • v) ⬝ᵥ ((w ⬝ᵥ v) • v) := by
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hvv, mul_one, pow_two]
          _ = 1 := by rw [← heq, hww]
      rcases sq_eq_one_iff.mp ht with ht | ht
      · exact Or.inl (heq.trans (by rw [ht, one_smul]))
      · exact Or.inr (heq.trans (by rw [ht, neg_one_smul]))
    · rintro (rfl | rfl)
      · exact ⟨hvv, hv⟩
      · simp [mulVec_neg, hvv, hv]

theorem cpg_transverse (v : V3) (hv : v ⬝ᵥ v = 1) :
    ∃ x : V3, v ⬝ᵥ x = 0 ∧ x ≠ 0 := by
  have hex : ∃ u : V3, v ⨯₃ u ≠ 0 := by
    by_contra! h
    have a := congrFun (h ![1,0,0]) 1
    have b := congrFun (h ![1,0,0]) 2
    have c := congrFun (h ![0,1,0]) 2
    norm_num [cross_apply] at a b c
    simp [dotProduct, Fin.sum_univ_three, a, b, c] at hv
  obtain ⟨u, hu⟩ := hex
  exact ⟨_, dot_self_cross v u, hu⟩

/-- A finite faithful group of proper rotations with a common unit pole is cyclic.
The coordinates in the perpendicular plane give an injective complex character. -/
theorem cpg_axis_cyclic {K : Type*} [Group K] [Finite K] (ρ : K →* RM)
    (hinj : Function.Injective ρ) (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (v : V3) (hv : v ⬝ᵥ v = 1)
    (hfix : ∀ g, ρ g *ᵥ v = v) : IsCyclic K := by
  obtain ⟨x, hx, hx0⟩ := cpg_transverse v hv
  let y := v ⨯₃ x
  let d := x ⬝ᵥ x
  have hd0 : d ≠ 0 := mt dotProduct_self_eq_zero.mp hx0
  have hy : y ⬝ᵥ y = d := by
    unfold y d
    rw [cross_dot_cross, hv, hx, one_mul, zero_mul, sub_zero]
  have hxy : x ⬝ᵥ y = 0 := dot_cross_self v x
  have hvy : v ⬝ᵥ y = 0 := dot_self_cross v x
  have hyx : y ⬝ᵥ x = 0 := (dotProduct_comm y x).trans hxy
  have ht : IsUnit (Matrix.det ![y,v,x]) := by
    rw [← triple_product_eq_det, isUnit_iff_ne_zero]
    exact ne_of_eq_of_ne hy hd0
  let a := fun g => (x ⬝ᵥ (ρ g *ᵥ x)) / d
  let b := fun g => (y ⬝ᵥ (ρ g *ᵥ x)) / d
  have coords (g : K) : ρ g *ᵥ x = a g • x + b g • y := by
    have hh : v ⬝ᵥ (ρ g *ᵥ x) = 0 := by
      have ht' : (ρ g)ᵀ *ᵥ v = v := by
        calc
          _ = (ρ g)ᵀ *ᵥ (ρ g *ᵥ v) := by rw [hfix]
          _ = v := by rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (hu g), one_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose, ht', hx]
    let T : RM := ![y,v,x]
    have he : T *ᵥ (ρ g *ᵥ x) = T *ᵥ (a g • x + b g • y) := by
      funext i
      change T i ⬝ᵥ (ρ g *ᵥ x) = T i ⬝ᵥ (a g • x + b g • y)
      fin_cases i <;> simp [T, dotProduct_add, dotProduct_smul, hyx, hxy, hx, hvy, hh,
        hy, show x ⬝ᵥ x = d from rfl, a, b, hd0]
    have cancel (z : V3) : T⁻¹ *ᵥ (T *ᵥ z) = z := by
      rw [mulVec_mulVec, nonsing_inv_mul T ht, one_mulVec]
    exact (cancel _).symm.trans ((congrArg (fun z => T⁻¹ *ᵥ z) he).trans (cancel _))
  have coordsY (g : K) : ρ g *ᵥ y = a g • y - b g • x := by
    have hyy : v ⨯₃ y = -x := by
      unfold y
      rw [cross_cross_eq_smul_sub_smul', hx, hv, zero_smul, one_smul, zero_sub]
    change ρ g *ᵥ (v ⨯₃ x) = _
    rw [cpg_cross_transport _ (hd g) (hu g), hfix, coords, map_add, map_smul, map_smul,
      hyy, smul_neg, sub_eq_add_neg] <;> rfl
  have prod (g h : K) : ρ (g*h) *ᵥ x =
      a h • (a g • x + b g • y) + b h • (a g • y - b g • x) := by
    rw [map_mul, ← mulVec_mulVec, coords h, mulVec_add, mulVec_smul, mulVec_smul,
      coords g, coordsY g]
  let f : K →* ℂ :=
    { toFun := fun g => ⟨a g, b g⟩
      map_one' := by
        apply Complex.ext <;> simp [a, b, hyx, d, show x ⬝ᵥ x ≠ 0 from hd0]
      map_mul' := by
        intro g h
        apply Complex.ext
        · change (x ⬝ᵥ (ρ (g*h) *ᵥ x)) / d = a g * a h - b g * b h
          rw [prod]
          simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxy,
            show x ⬝ᵥ x = d from rfl]
          field_simp <;> ring
        · change (y ⬝ᵥ (ρ (g*h) *ᵥ x)) / d = a g * b h + b g * a h
          rw [prod]
          simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hyx, hy]
          field_simp <;> ring }
  apply isCyclic_of_injective_ringHom f
  intro g h he
  have ha : a g = a h := congrArg Complex.re he
  have hb : b g = b h := congrArg Complex.im he
  have hm : Matrix.of ![y,v,x] * (ρ g)ᵀ = Matrix.of ![y,v,x] * (ρ h)ᵀ := by
    rw [cpg_rows_mul, cpg_rows_mul, hfix, hfix, coordsY, coordsY, coords, coords, ha, hb]
  apply hinj
  apply Matrix.transpose_injective
  have he' := congrArg (fun M : RM => (Matrix.of ![y,v,x])⁻¹ * M) hm
  have ht' : IsUnit (Matrix.of ![y,v,x]).det := ht
  simpa only [← mul_assoc, nonsing_inv_mul _ ht', one_mul] using he'

section ActualPoles
open MulAction
variable {K : Type*} [Group K] [Fintype K]

/-- The sphere points fixed by some nonidentity element. -/
def cpgPoleSet (ρ : K →* RM) : Set (V3) :=
  {v | v ⬝ᵥ v = 1 ∧ ∃ g : K, g ≠ 1 ∧ ρ g *ᵥ v = v}

/-- Realize a row of the orbit table by the actual action on the sphere. -/
def CpgHasPoleRow (ρ : K →* RM) (i : Fin 11) : Prop :=
  ∃ (ft : Fintype (cpgPoleSet ρ)) (act : MulAction K (cpgPoleSet ρ)),
    letI := ft
    letI := act
    ∃ (fq : Fintype (Quotient (orbitRel K (cpgPoleSet ρ))))
      (fs : ∀ x : cpgPoleSet ρ, Fintype (stabilizer K x)),
    letI := fq
    letI := fs
    (∀ (g : K) (x : cpgPoleSet ρ), (g • x).val = ρ g *ᵥ x.val) ∧
    cpgPoleRows i = (Fintype.card K, cpgOrbitCount K (cpgPoleSet ρ) 2,
      cpgOrbitCount K (cpgPoleSet ρ) 3, cpgOrbitCount K (cpgPoleSet ρ) 4,
      cpgOrbitCount K (cpgPoleSet ρ) 6)

/-- Every faithful finite lattice rotation group realizes one of the eleven rows.
No pole-action or stabilizer hypotheses are required. -/
theorem cpg_pole_exhaustion (ρ : K →* RM) (hinj : Function.Injective ρ)
    (hu : ∀ g, ρ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hd : ∀ g, (ρ g).det = 1) (hl : CpgPreservesLattice (Set.range ρ)) :
    ∃ i : Fin 11, CpgHasPoleRow ρ i := by
  classical
  have two (g : K) (hg : g ≠ 1) :=
    cpg_two_poles (ρ g) (hu g) (hd g) (fun h => hg (hinj (h.trans (map_one ρ).symm)))
  have hf : (cpgPoleSet ρ).Finite := by
    let F : {g : K // g ≠ 1} → Set (V3) :=
      fun g => {v | v ⬝ᵥ v = 1 ∧ ρ g.val *ᵥ v = v}
    have hs (g : {g : K // g ≠ 1}) : (F g).Finite := by
      obtain ⟨v, _, he⟩ := two g.val g.property
      apply ((Set.finite_singleton (-v)).insert v).subset
      intro w hw
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (he w).mp hw
    apply (Set.finite_iUnion hs).subset
    rintro v ⟨hv, g, hg, hgv⟩
    exact Set.mem_iUnion.mpr ⟨⟨g,hg⟩, hv, hgv⟩
  let X := ↥(cpgPoleSet ρ)
  letI : Fintype X := hf.fintype
  have closed (g : K) (x : X) : ρ g *ᵥ x.val ∈ cpgPoleSet ρ := by
    obtain ⟨hx, h, hh, hfix⟩ := x.property
    constructor
    · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
        (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (hu g), one_mulVec, hx]
    · refine ⟨g*h*g⁻¹, ?_, ?_⟩
      · intro he
        have hconj := congrArg (fun a => g⁻¹ * (a * g)) he
        exact hh (by simpa only [inv_mul_cancel_right, inv_mul_cancel_left, one_mul, inv_mul_cancel] using hconj)
      · rw [mulVec_mulVec, ← map_mul, inv_mul_cancel_right, map_mul, ← mulVec_mulVec, hfix]
  letI act : MulAction K X :=
    { smul := fun g x => ⟨ρ g *ᵥ x.val, closed g x⟩
      one_smul := fun x => Subtype.ext (by change ρ 1 *ᵥ x.val = x.val; rw [map_one, one_mulVec])
      mul_smul := fun g h x => Subtype.ext (by
        change ρ (g*h) *ᵥ x.val = ρ g *ᵥ (ρ h *ᵥ x.val)
        rw [map_mul, mulVec_mulVec]) }
  have hfix (g : K) (hg : g ≠ 1) : Fintype.card (fixedBy X g) = 2 := by
    obtain ⟨v, hv, he⟩ := two g hg
    let pair : Bool → (V3) := fun b => if b then v else -v
    have hp (b : Bool) : pair b ⬝ᵥ pair b = 1 ∧ ρ g *ᵥ pair b = pair b :=
      (he _).mpr (by cases b <;> simp [pair])
    let f : Bool → fixedBy X g := fun b =>
      ⟨⟨pair b, (hp b).1, g, hg, (hp b).2⟩, mem_fixedBy.mpr (Subtype.ext (hp b).2)⟩
    have hin : Function.Injective f := by
      intro a b hab
      have h : pair a = pair b := congrArg (fun p : fixedBy X g => p.val.val) hab
      cases a <;> cases b
      · rfl
      · exact (hv h.symm).elim
      · exact (hv h).elim
      · rfl
    have hsur : Function.Surjective f := by
      intro x
      have hx : ρ g *ᵥ x.val.val = x.val.val :=
        congrArg Subtype.val (mem_fixedBy.mp x.property)
      rcases (he _).mp ⟨x.val.property.1, hx⟩ with hh | hh
      · exact ⟨true, Subtype.ext (Subtype.ext hh.symm)⟩
      · exact ⟨false, Subtype.ext (Subtype.ext hh.symm)⟩
    exact (Fintype.card_congr (Equiv.ofBijective f ⟨hin, hsur⟩)).symm.trans Fintype.card_bool
  have hcyc (x : X) : IsCyclic (stabilizer K x) := by
    refine cpg_axis_cyclic (ρ.comp (stabilizer K x).subtype) (hinj.comp Subtype.val_injective)
      (fun g => hu g.val) (fun g => hd g.val) x.val x.property.1 ?_
    intro g
    exact congrArg Subtype.val (mem_stabilizer_iff.mp g.property)
  have hnt (x : X) : 1 < Fintype.card (stabilizer K x) := by
    obtain ⟨g, hg, h⟩ := x.property.2
    exact Fintype.one_lt_card_iff.mpr ⟨⟨g, mem_stabilizer_iff.mpr (Subtype.ext h)⟩, 1,
      fun he => hg (congrArg Subtype.val he)⟩
  obtain ⟨i, hi⟩ := cpg_rotation_action K X ρ hinj hu hd hl hfix hcyc hnt
  exact ⟨i, inferInstanceAs (Fintype X), act, inferInstance, inferInstance, fun _ _ => rfl, hi⟩
end ActualPoles

/-- In the original SS-12 setting the actual rotation image, with its given matrices,
realizes one of the eleven orbit profiles. This does not identify an orthogonal frame. -/
theorem cpg_rotation_table (G : Set RM) (hf : G.Finite) (ho : (1 : RM) ∈ G)
    (hm : ∀ R ∈ G, ∀ S ∈ G, R * S ∈ G)
    (hu : ∀ R ∈ G, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hl : CpgPreservesLattice G) :
    ∃ H : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ), ∃ ft : Fintype H,
      letI := ft
      let ρ := (Matrix.orthogonalGroup (Fin 3) ℝ).subtype.comp H.subtype
      Set.range ρ = cpgRotations G ∧ ∃ i : Fin 11, CpgHasPoleRow ρ i := by
  classical
  obtain ⟨hfin, hone, hmul, horth, hlat⟩ := cpg_rotation_reduction G hf ho hm hu hl
  let S : Set (Matrix.orthogonalGroup (Fin 3) ℝ) := (Matrix.orthogonalGroup (Fin 3) ℝ).subtype ⁻¹' cpgRotations G
  have hs : S.Finite := hfin.preimage (show Set.InjOn (Matrix.orthogonalGroup (Fin 3) ℝ).subtype S from
    (show Function.Injective (Matrix.orthogonalGroup (Fin 3) ℝ).subtype from Subtype.val_injective).injOn)
  have h1 : (1 : Matrix.orthogonalGroup (Fin 3) ℝ) ∈ S := hone
  have hprod : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S :=
    fun A ha B hb => hmul A.val ha B.val hb
  have hinv : ∀ A ∈ S, A⁻¹ ∈ S := by
    intro A ha
    letI : Finite ↥S := hs.to_subtype
    let f : S → S := fun B => ⟨A * B.val, hprod A ha B.val B.property⟩
    have hin : Function.Injective f := by
      intro B C he
      exact Subtype.ext (mul_left_cancel (show A * B.val = A * C.val from congrArg Subtype.val he))
    obtain ⟨B, hb⟩ := Finite.surjective_of_injective hin ⟨1,h1⟩
    have he : A * B.val = 1 := congrArg Subtype.val hb
    have h : A⁻¹ = B.val := by rw [← inv_mul_cancel_left A B.val, he, mul_one]
    rw [h]
    exact B.property
  let H : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ) :=
    { carrier := S, one_mem' := h1, mul_mem' := fun ha hb => hprod _ ha _ hb,
      inv_mem' := fun ha => hinv _ ha }
  letI ft : Fintype H := hs.fintype
  let ρ := (Matrix.orthogonalGroup (Fin 3) ℝ).subtype.comp H.subtype
  have hr : Set.range ρ = cpgRotations G := by
    ext R
    constructor
    · rintro ⟨a,rfl⟩
      exact a.property
    · intro hR
      exact ⟨⟨⟨R,horth R hR⟩,hR⟩,rfl⟩
  refine ⟨H, ft, hr, cpg_pole_exhaustion ρ ?_ ?_ ?_ (by rwa [hr])⟩
  · intro g h he
    exact Subtype.ext (Subtype.ext he)
  · exact fun g => g.val.property
  · intro g
    have hg : ρ g ∈ cpgRotations G := g.property
    exact hg.1

/-- Row zero has the trivial rotation image. Its only lifts are the identity
and the inversion group. The argument uses the order in the row, not a
preassigned representative of the group. -/
theorem cpg_trivial_rotation_frame {K : Type*} [Group K] [Fintype K] (ρ : K →* RM)
    (hr : CpgHasPoleRow ρ 0) :
    CpgConj (Set.range ρ) (cpgRealSet (cpgRotationIndex 0)) := by
  obtain ⟨ft, act, fq, fs, _, hrow⟩ := hr
  have hc : Fintype.card K = 1 := (congrArg Prod.fst hrow).symm
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hc
  have he : Set.range ρ = {1} := by
    ext R
    constructor
    · rintro ⟨g,rfl⟩
      rw [(ha g).trans (ha 1).symm, map_one]
      exact Set.mem_singleton _
    · rintro r
      exact ⟨1,(map_one ρ).trans (Set.mem_singleton_iff.mp r).symm⟩
  refine ⟨1, by simp [Matrix.mem_orthogonalGroup_iff'], ?_⟩
  have h0 : cpgElems (cpgRotationIndex 0) = [1] := by decide +kernel
  simp [he, cpgRealSet, cpgRealFinset, h0, cpgEmbed,
    Matrix.mul_nonsing_inv _ (cpgBasis_isUnit_det _)]

end Coelestis.SolidState
