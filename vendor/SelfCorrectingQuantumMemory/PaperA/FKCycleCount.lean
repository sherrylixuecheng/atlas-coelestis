module
public import PaperA.FKClusters

/-! Counting cycles by the binary incidence matrix, including isolated vertices. -/
@[expose] public section
namespace PaperA.FK
noncomputable section
open scoped Classical BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E)

def columns (η : Finset E) : Matrix V η Bit := fun v e => incident G v e
def extendBits (η : Finset E) (s : Bits η) : Bits E :=
  fun e => if h : e ∈ η then s ⟨e,h⟩ else 0

omit [Fintype V] in
theorem extend_boundary (η : Finset E) (s : Bits η) :
    (incident G).mulVecLin (extendBits η s) = (columns G η).mulVecLin s := by
  funext v
  let f := fun e => incident G v e * extendBits η s e
  change (∑ e, f e) = ∑ e : η, columns G η v e * s e
  calc
    _ = ∑ e ∈ η, f e := (Finset.sum_subset (Finset.subset_univ _) (fun e _ h => by simp [f,extendBits,h])).symm
    _ = ∑ e : η, f e := (η.sum_coe_sort f).symm
    _ = _ := Finset.sum_congr rfl fun e _ => by simp [f,extendBits,columns,e.property]

def cycleEquiv (η : Finset E) : cycles G η ≃ LinearMap.ker (columns G η).mulVecLin where
  toFun s := ⟨fun e => s.val e,by
    rw [LinearMap.mem_ker,← extend_boundary]
    have h : extendBits η (fun e : η => s.val e) = s.val := by
      funext e; by_cases he : e ∈ η <;> simp [extendBits,he]
      exact (s.property.2 e he).symm
    rw [h]; exact s.property.1⟩
  invFun s := ⟨extendBits η s.val,
    (show (incident G).mulVecLin (extendBits η s.val) = 0 from (extend_boundary G η _).trans s.property),
    fun e he => by simp [extendBits,he]⟩
  left_inv s := by
    ext e; change extendBits η _ e = s.val e
    by_cases he : e ∈ η <;> simp [extendBits,he]
    exact (s.property.2 e he).symm
  right_inv s := by ext e; simp [extendBits]

omit [Fintype E] in
theorem transpose_apply (η : Finset E) (f : Bits V) (e : η) :
    (columns G η).transpose.mulVecLin f e = f (G.src e) + f (G.dst e) := by
  change (∑ v, ((if v = G.src e.val then 1 else 0) + (if v = G.dst e.val then 1 else 0) : Bit) * f v) = _
  simp [add_mul,ite_mul,Finset.sum_add_distrib]

omit [Fintype E] in
theorem transpose_ker (η : Finset E) : LinearMap.ker (columns G η).transpose.mulVecLin = spins G η := by
  ext f
  constructor
  · intro h e he
    have h' := congrFun (LinearMap.mem_ker.mp h) (⟨e,he⟩ : η)
    rw [transpose_apply] at h'
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg,ZModModule.neg_eq_self] using h')
  · intro h
    apply LinearMap.mem_ker.mpr
    funext e; rw [transpose_apply,h e e.property,ZModModule.add_self]; rfl

theorem cycle_count (η : Finset E) :
    Nat.card (cycles G η) * 2 ^ Fintype.card V = 2 ^ clusters G η * 2 ^ η.card := by
  let M := columns G η
  have d := M.mulVecLin.finrank_range_add_finrank_ker
  have t := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin] at d
  rw [Matrix.finrank_range_mulVecLin] at t
  rw [Matrix.rank_transpose,transpose_ker,spin_dimension,Module.finrank_pi] at t
  rw [Module.finrank_pi,Fintype.card_coe] at d
  rw [Nat.card_congr (cycleEquiv G η),Module.natCard_eq_pow_finrank (K:=Bit),Nat.card_zmod,
    ← pow_add,← pow_add]
  congr 1
  change Module.finrank Bit (LinearMap.ker M.mulVecLin) + _ = _
  omega

end
end PaperA.FK
