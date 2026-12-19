import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic

/-!
# PP-03 · Eightfold way: SU(3) flavour multiplets (proof)

Proofs of the statements in `CoelestisStatements/ParticlePhysics/EightfoldWay.lean`, under the same
names. Catalogue id PP-03.

**Proof sketch.**
* `3 ⊗ 3̄`. The trace is invariant under `A ↦ U A U†` because `tr (U A U†) = tr (A U† U) = tr A`,
  and `U (c 1) U† = c 1`. Every matrix splits as `(A - (tr A / 3) 1) + (tr A / 3) 1`, and a
  traceless multiple of `1` is `0`; so the two subspaces are complementary, of dimensions
  `9 - 1 = 8` and `1`.
* `3 ⊗ 3`. `(U A Uᵀ)ᵀ = U Aᵀ Uᵀ`, so symmetry and antisymmetry are preserved, and
  `A = (A + Aᵀ)/2 + (A - Aᵀ)/2`. The ε-map `v ↦ ε_{ijk} v_k` is injective with image exactly the
  antisymmetric matrices, so they have dimension 3 and the symmetric ones `9 - 3 = 6`. The cofactor
  identity `M [v]_ε Mᵀ = [(adj M)ᵀ v]_ε` (checked entry by entry) and `adj U = U⁻¹ = U†` for
  `U ∈ SU(3)` give `U [v]_ε Uᵀ = [Ū v]_ε`: the antisymmetric part transforms with `Ū`, i.e. as `3̄`.
* `3 ⊗ 3 ⊗ 3`. `U ⊗ U ⊗ U` commutes with the index exchanges `P₁₂`, `P₂₃` (reindex the sums), hence
  with the symmetrizer and the antisymmetrizer (linear combinations of products of `P₁₂`, `P₂₃`).
  This gives invariance of all the pieces. The symmetrizer `S` and antisymmetrizer `A` are
  projections onto the totally symmetric and totally antisymmetric tensors with `S A = A S = 0`, so
  `T = S T + A T + (T - S T - A T)` is the decomposition `(10 ⊕ 1) ⊕ mixed`. Dimensions: a
  totally symmetric tensor is fixed by its ten components on weakly increasing index triples (a
  linear isomorphism with `ℂ¹⁰`); the totally antisymmetric tensors are the multiples of one
  non-zero tensor; so the mixed part has dimension `27 - 11 = 16`. Within tensors symmetric in the
  first pair (dimension 18, again by an explicit isomorphism) the decuplet has the complement
  `mixed ∩ Sym₁₂` of dimension 8; tensors antisymmetric in the first pair have dimension
  `27 - 18 = 9` and contain the singlet with complement `mixed ∩ Anti₁₂` of dimension 8. Finally
  `T = (T + P₁₂ T)/2 + (T - P₁₂ T)/2` splits the mixed part into these two octets, because
  `S P₁₂ = S` and `A P₁₂ = -A`.
-/

namespace Coelestis.ParticlePhysics

open Matrix Module

/-! ## Two quarks: `3 ⊗ 3̄` and `3 ⊗ 3` as `3 × 3` matrices -/

/-- `3 ⊗ 3̄` and `3 ⊗ 3` are both modelled on `3 × 3` complex matrices. -/
abbrev FlavourMat := Matrix (Fin 3) (Fin 3) ℂ

/-- The action of `U` on `3 ⊗ 3̄` (quark–antiquark): `A ↦ U A U†`. -/
def flavourMesonAct (U : FlavourMat) (A : FlavourMat) : FlavourMat := U * A * star U

/-- The action of `U` on `3 ⊗ 3` (two quarks): `A ↦ U A Uᵀ`. -/
def flavourDiquarkAct (U : FlavourMat) (A : FlavourMat) : FlavourMat := U * A * Uᵀ

/-- The octet `8`: traceless matrices. -/
def flavourOctet : Submodule ℂ FlavourMat := LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)

/-- The singlet `1` of `3 ⊗ 3̄`: multiples of the identity matrix. -/
def flavourSinglet : Submodule ℂ FlavourMat := Submodule.span ℂ {1}

/-- The sextet `6`: symmetric matrices `Aᵀ = A`. -/
def flavourSextet : Submodule ℂ FlavourMat where
  carrier := {A | Aᵀ = A}
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_add, hA, hB]
  zero_mem' := by simp
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_smul, hA]

/-- The antitriplet `3̄`: antisymmetric matrices `Aᵀ = -A`. -/
def flavourAntitriplet : Submodule ℂ FlavourMat where
  carrier := {A | Aᵀ = -A}
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c A hA
    simp only [Set.mem_ofPred_eq] at *
    rw [transpose_smul, hA, smul_neg]

/-- The antisymmetric matrix `ε_{ijk} v_k` attached to a vector `v` (the ε-tensor map). -/
def flavourEpsMat (v : Fin 3 → ℂ) : FlavourMat :=
  !![0, v 2, -v 1; -v 2, 0, v 0; v 1, -v 0, 0]

/-- The ε-tensor map as a linear map. -/
def flavourEpsMatLin : (Fin 3 → ℂ) →ₗ[ℂ] FlavourMat where
  toFun := flavourEpsMat
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [flavourEpsMat] <;> ring
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [flavourEpsMat]

theorem flavour_star_mul_self {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ) :
    star U * U = 1 :=
  (mem_unitaryGroup_iff').mp (mem_specialUnitaryGroup_iff.mp hU).1

theorem flavour_mul_star_self {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ) :
    U * star U = 1 :=
  (mem_unitaryGroup_iff).mp (mem_specialUnitaryGroup_iff.mp hU).1

/-- **`3 ⊗ 3̄`: the octet is invariant under `A ↦ U A U†` for `U ∈ SU(3)`.** -/
theorem flavourOctet_invariant {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ)
    {A : FlavourMat} (hA : A ∈ flavourOctet) : flavourMesonAct U A ∈ flavourOctet := by
  simp only [flavourOctet, LinearMap.mem_ker, traceLinearMap_apply, flavourMesonAct] at *
  rw [trace_mul_cycle, flavour_star_mul_self hU, one_mul, hA]

/-- **`3 ⊗ 3̄`: the singlet is invariant under `A ↦ U A U†` for `U ∈ SU(3)`.** -/
theorem flavourSinglet_invariant {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ)
    {A : FlavourMat} (hA : A ∈ flavourSinglet) : flavourMesonAct U A ∈ flavourSinglet := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
  have : flavourMesonAct U (c • (1 : FlavourMat)) = c • 1 := by
    rw [flavourMesonAct, mul_smul_comm, mul_one, smul_mul_assoc, flavour_mul_star_self hU]
  rw [this]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)

/-- **`3 ⊗ 3̄ = 8 ⊕ 1`.** -/
theorem isCompl_flavourOctet_flavourSinglet : IsCompl flavourOctet flavourSinglet := by
  constructor
  · rw [Submodule.disjoint_def]
    intro A hA8 hA1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA1
    simp only [flavourOctet, LinearMap.mem_ker, traceLinearMap_apply, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul] at hA8
    have hc : c = 0 := by
      rcases mul_eq_zero.mp hA8 with h | h
      · exact h
      · norm_num at h
    simp [hc]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro A
    rw [Submodule.mem_sup]
    refine ⟨A - (trace A / 3) • 1, ?_, (trace A / 3) • 1,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1), by abel⟩
    simp only [flavourOctet, LinearMap.mem_ker, traceLinearMap_apply, trace_sub, trace_smul,
      trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring

/-- **The singlet of `3 ⊗ 3̄` has dimension 1.** -/
theorem finrank_flavourSinglet : finrank ℂ flavourSinglet = 1 :=
  finrank_span_singleton one_ne_zero

/-- **The octet of `3 ⊗ 3̄` has dimension 8.** -/
theorem finrank_flavourOctet : finrank ℂ flavourOctet = 8 := by
  have h := Submodule.finrank_add_eq_of_isCompl isCompl_flavourOctet_flavourSinglet
  rw [finrank_flavourSinglet, finrank_matrix, Fintype.card_fin, Module.finrank_self] at h
  omega

/-- **`3 ⊗ 3`: the sextet is invariant under `A ↦ U A Uᵀ` (for every `3 × 3` matrix `U`).** -/
theorem flavourSextet_invariant (U : FlavourMat) {A : FlavourMat} (hA : A ∈ flavourSextet) :
    flavourDiquarkAct U A ∈ flavourSextet := by
  change (U * A * Uᵀ)ᵀ = U * A * Uᵀ
  have hA' : Aᵀ = A := hA
  rw [transpose_mul, transpose_mul, transpose_transpose, hA', Matrix.mul_assoc]

/-- **`3 ⊗ 3`: the antitriplet is invariant under `A ↦ U A Uᵀ` (for every `U`).** -/
theorem flavourAntitriplet_invariant (U : FlavourMat) {A : FlavourMat}
    (hA : A ∈ flavourAntitriplet) :
    flavourDiquarkAct U A ∈ flavourAntitriplet := by
  change (U * A * Uᵀ)ᵀ = -(U * A * Uᵀ)
  have hA' : Aᵀ = -A := hA
  rw [transpose_mul, transpose_mul, transpose_transpose, hA', Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

/-- **`3 ⊗ 3 = 6 ⊕ 3̄`.** -/
theorem isCompl_flavourSextet_flavourAntitriplet : IsCompl flavourSextet flavourAntitriplet := by
  constructor
  · rw [Submodule.disjoint_def]
    intro A hS hA
    have hS' : Aᵀ = A := hS
    have hA' : Aᵀ = -A := hA
    have h2 : (2 : ℂ) • A = 0 := by
      rw [two_smul]; nth_rw 1 [← hS']; rw [hA', neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro A
    rw [Submodule.mem_sup]
    refine ⟨(1 / 2 : ℂ) • (A + Aᵀ), ?_, (1 / 2 : ℂ) • (A - Aᵀ), ?_, ?_⟩
    · change ((1 / 2 : ℂ) • (A + Aᵀ))ᵀ = (1 / 2 : ℂ) • (A + Aᵀ)
      rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
    · change ((1 / 2 : ℂ) • (A - Aᵀ))ᵀ = -((1 / 2 : ℂ) • (A - Aᵀ))
      rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
    · rw [← smul_add]
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring

theorem flavourEpsMat_mem_flavourAntitriplet (v : Fin 3 → ℂ) :
    flavourEpsMat v ∈ flavourAntitriplet := by
  change (flavourEpsMat v)ᵀ = -flavourEpsMat v
  ext i j; fin_cases i <;> fin_cases j <;> simp [flavourEpsMat]

/-- The ε-map `v ↦ ε_{ijk} v_k` is injective. -/
theorem flavourEpsMat_injective : Function.Injective flavourEpsMat := by
  intro v w h
  funext k
  fin_cases k
  · have := congrFun (congrFun h 1) 2; simpa [flavourEpsMat] using this
  · have := congrFun (congrFun h 2) 0; simpa [flavourEpsMat] using this
  · have := congrFun (congrFun h 0) 1; simpa [flavourEpsMat] using this

/-- Every antisymmetric matrix is `flavourEpsMat v` for a (unique) vector `v`. -/
theorem exists_flavourEpsMat_of_mem_flavourAntitriplet {A : FlavourMat}
    (hA : A ∈ flavourAntitriplet) :
    ∃ v, A = flavourEpsMat v := by
  have hA' : Aᵀ = -A := hA
  have h : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA' i) j; simpa using this
  have hd : ∀ i, A i i = 0 := fun i => by
    have := h i i
    exact CharZero.eq_neg_self_iff.mp this
  refine ⟨![A 1 2, A 2 0, A 0 1], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flavourEpsMat, hd, h 0 1, h 1 2, h 2 0]

/-- The image of the ε-map is exactly the antisymmetric matrices (so `3̄ ≅ ℂ³` linearly). -/
theorem range_flavourEpsMatLin : LinearMap.range flavourEpsMatLin = flavourAntitriplet := by
  ext A
  constructor
  · rintro ⟨v, rfl⟩; exact flavourEpsMat_mem_flavourAntitriplet v
  · intro hA
    obtain ⟨v, rfl⟩ := exists_flavourEpsMat_of_mem_flavourAntitriplet hA
    exact ⟨v, rfl⟩

/-- **The antisymmetric part of `3 ⊗ 3` has dimension 3.** -/
theorem finrank_flavourAntitriplet : finrank ℂ flavourAntitriplet = 3 := by
  rw [← range_flavourEpsMatLin, LinearMap.finrank_range_of_inj flavourEpsMat_injective,
    finrank_fin_fun]

/-- **The symmetric part of `3 ⊗ 3` has dimension 6.** -/
theorem finrank_flavourSextet : finrank ℂ flavourSextet = 6 := by
  have h := Submodule.finrank_add_eq_of_isCompl isCompl_flavourSextet_flavourAntitriplet
  rw [finrank_flavourAntitriplet, finrank_matrix, Fintype.card_fin, Module.finrank_self] at h
  omega

/-- Cofactor identity: `M [v]_ε Mᵀ = [(adj M)ᵀ v]_ε` for every `3 × 3` matrix `M`. -/
theorem mul_flavourEpsMat_mul_transpose (M : FlavourMat) (v : Fin 3 → ℂ) :
    M * flavourEpsMat v * Mᵀ = flavourEpsMat ((adjugate M)ᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
    simp [flavourEpsMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The antisymmetric part of `3 ⊗ 3` transforms as `3̄`.** -/
theorem flavourDiquarkAct_flavourEpsMat {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ)
    (v : Fin 3 → ℂ) :
    flavourDiquarkAct U (flavourEpsMat v) = flavourEpsMat (U.map star *ᵥ v) := by
  have hdet : U.det = 1 := (mem_specialUnitaryGroup_iff.mp hU).2
  have hadj : adjugate U = star U := by
    have h1 : U * adjugate U = 1 := by rw [mul_adjugate, hdet, one_smul]
    calc adjugate U = (star U * U) * adjugate U := by rw [flavour_star_mul_self hU, one_mul]
      _ = star U := by rw [Matrix.mul_assoc, h1, mul_one]
  rw [flavourDiquarkAct, mul_flavourEpsMat_mul_transpose, hadj]
  congr 2

/-! ## Three quarks: `3 ⊗ 3 ⊗ 3` as tensors `T_{ijk}` -/

/-- `3 ⊗ 3 ⊗ 3`: complex tensors with three flavour indices. -/
abbrev FlavourTensor3 := Fin 3 → Fin 3 → Fin 3 → ℂ

/-- The action of `U` on `3 ⊗ 3 ⊗ 3`: `T_{ijk} ↦ Σ U_{ia} U_{jb} U_{kc} T_{abc}`. -/
def flavourBaryonAct (U : FlavourMat) : FlavourTensor3 →ₗ[ℂ] FlavourTensor3 where
  toFun T i j k := ∑ a, ∑ b, ∑ c, U i a * U j b * U k c * T a b c
  map_add' T S := by
    funext i j k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z T := by
    funext i j k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    ring

/-- Exchange of the first two indices, `(P₁₂ T)_{ijk} = T_{jik}`. -/
def flavourSwap12 : FlavourTensor3 →ₗ[ℂ] FlavourTensor3 where
  toFun T i j k := T j i k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exchange of the last two indices, `(P₂₃ T)_{ijk} = T_{ikj}`. -/
def flavourSwap23 : FlavourTensor3 →ₗ[ℂ] FlavourTensor3 where
  toFun T i j k := T i k j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The symmetrizer: the average of `T` over the six permutations of its indices. -/
noncomputable def flavourSymmetrizer : FlavourTensor3 →ₗ[ℂ] FlavourTensor3 :=
  (1 / 6 : ℂ) • (LinearMap.id + flavourSwap12 + flavourSwap23 +
    flavourSwap12 ∘ₗ flavourSwap23 ∘ₗ flavourSwap12 + flavourSwap12 ∘ₗ flavourSwap23 +
    flavourSwap23 ∘ₗ flavourSwap12)

/-- The antisymmetrizer: the signed average of `T` over the six permutations of its indices. -/
noncomputable def flavourAntisymmetrizer : FlavourTensor3 →ₗ[ℂ] FlavourTensor3 :=
  (1 / 6 : ℂ) • (LinearMap.id - flavourSwap12 - flavourSwap23 -
    flavourSwap12 ∘ₗ flavourSwap23 ∘ₗ flavourSwap12 + flavourSwap12 ∘ₗ flavourSwap23 +
    flavourSwap23 ∘ₗ flavourSwap12)

/-- The decuplet `10`: totally symmetric tensors. -/
def flavourDecuplet : Submodule ℂ FlavourTensor3 where
  carrier := {T | ∀ i j k, T j i k = T i j k ∧ T i k j = T i j k}
  add_mem' := by
    intro T S hT hS i j k
    simp only [Pi.add_apply, (hT i j k).1, (hT i j k).2, (hS i j k).1, (hS i j k).2, and_self]
  zero_mem' := by intro i j k; simp
  smul_mem' := by
    intro z T hT i j k
    simp only [Pi.smul_apply, (hT i j k).1, (hT i j k).2, and_self]

/-- The singlet `1` of `3 ⊗ 3 ⊗ 3`: totally antisymmetric tensors. -/
def flavourBaryonSinglet : Submodule ℂ FlavourTensor3 where
  carrier := {T | ∀ i j k, T j i k = -T i j k ∧ T i k j = -T i j k}
  add_mem' := by
    intro T S hT hS i j k
    simp only [Pi.add_apply, (hT i j k).1, (hT i j k).2, (hS i j k).1, (hS i j k).2, neg_add,
      and_self]
  zero_mem' := by intro i j k; simp
  smul_mem' := by
    intro z T hT i j k
    simp only [Pi.smul_apply, (hT i j k).1, (hT i j k).2, smul_neg, and_self]

/-- The mixed-symmetry part (dimension 16): tensors killed by both the symmetrizer and the
antisymmetrizer. -/
noncomputable def flavourMixed : Submodule ℂ FlavourTensor3 :=
  LinearMap.ker flavourSymmetrizer ⊓ LinearMap.ker flavourAntisymmetrizer

theorem flavourSymmetrizer_apply (T : FlavourTensor3) (i j k : Fin 3) :
    flavourSymmetrizer T i j k =
      (1 / 6 : ℂ) * (T i j k + T j i k + T i k j + T k j i + T j k i + T k i j) := rfl

theorem flavourAntisymmetrizer_apply (T : FlavourTensor3) (i j k : Fin 3) :
    flavourAntisymmetrizer T i j k =
      (1 / 6 : ℂ) * (T i j k - T j i k - T i k j - T k j i + T j k i + T k i j) := rfl

theorem flavourBaryonAct_flavourSwap12 (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourSwap12 = flavourSwap12 ∘ₗ flavourBaryonAct U := by
  apply LinearMap.ext; intro T; funext i j k
  change ∑ a, ∑ b, ∑ c, U i a * U j b * U k c * T b a c =
    ∑ a, ∑ b, ∑ c, U j a * U i b * U k c * T a b c
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem flavourBaryonAct_flavourSwap23 (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourSwap23 = flavourSwap23 ∘ₗ flavourBaryonAct U := by
  apply LinearMap.ext; intro T; funext i j k
  change ∑ a, ∑ b, ∑ c, U i a * U j b * U k c * T a c b =
    ∑ a, ∑ b, ∑ c, U i a * U k b * U j c * T a b c
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem flavourBaryonAct_flavourSymmetrizer (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourSymmetrizer = flavourSymmetrizer ∘ₗ flavourBaryonAct U := by
  have h12 := flavourBaryonAct_flavourSwap12 U
  have h23 := flavourBaryonAct_flavourSwap23 U
  simp only [flavourSymmetrizer, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add,
    LinearMap.add_comp, LinearMap.comp_id, LinearMap.id_comp]
  have h12' : ∀ f : FlavourTensor3 →ₗ[ℂ] FlavourTensor3,
      flavourBaryonAct U ∘ₗ (flavourSwap12 ∘ₗ f) = flavourSwap12 ∘ₗ (flavourBaryonAct U ∘ₗ f) :=
    fun f => by rw [← LinearMap.comp_assoc, h12, LinearMap.comp_assoc]
  have h23' : ∀ f : FlavourTensor3 →ₗ[ℂ] FlavourTensor3,
      flavourBaryonAct U ∘ₗ (flavourSwap23 ∘ₗ f) = flavourSwap23 ∘ₗ (flavourBaryonAct U ∘ₗ f) :=
    fun f => by rw [← LinearMap.comp_assoc, h23, LinearMap.comp_assoc]
  simp only [LinearMap.comp_assoc, h12', h23', h12, h23]

theorem flavourBaryonAct_flavourAntisymmetrizer (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourAntisymmetrizer =
      flavourAntisymmetrizer ∘ₗ flavourBaryonAct U := by
  have h12 := flavourBaryonAct_flavourSwap12 U
  have h23 := flavourBaryonAct_flavourSwap23 U
  simp only [flavourAntisymmetrizer, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add,
    LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id,
    LinearMap.id_comp]
  have h12' : ∀ f : FlavourTensor3 →ₗ[ℂ] FlavourTensor3,
      flavourBaryonAct U ∘ₗ (flavourSwap12 ∘ₗ f) = flavourSwap12 ∘ₗ (flavourBaryonAct U ∘ₗ f) :=
    fun f => by rw [← LinearMap.comp_assoc, h12, LinearMap.comp_assoc]
  have h23' : ∀ f : FlavourTensor3 →ₗ[ℂ] FlavourTensor3,
      flavourBaryonAct U ∘ₗ (flavourSwap23 ∘ₗ f) = flavourSwap23 ∘ₗ (flavourBaryonAct U ∘ₗ f) :=
    fun f => by rw [← LinearMap.comp_assoc, h23, LinearMap.comp_assoc]
  simp only [LinearMap.comp_assoc, h12', h23', h12, h23]

/-- **`3 ⊗ 3 ⊗ 3`: the decuplet is invariant under `U ⊗ U ⊗ U` (for every `U`).** -/
theorem flavourDecuplet_invariant (U : FlavourMat) {T : FlavourTensor3}
    (hT : T ∈ flavourDecuplet) :
    flavourBaryonAct U T ∈ flavourDecuplet := by
  have e12 : flavourSwap12 T = T := by funext i j k; exact (hT i j k).1
  have e23 : flavourSwap23 T = T := by funext i j k; exact (hT i j k).2
  have f12 : flavourSwap12 (flavourBaryonAct U T) = flavourBaryonAct U T := by
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourSwap12, LinearMap.comp_apply, e12]
  have f23 : flavourSwap23 (flavourBaryonAct U T) = flavourBaryonAct U T := by
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourSwap23, LinearMap.comp_apply, e23]
  intro i j k
  exact ⟨congrFun (congrFun (congrFun f12 i) j) k, congrFun (congrFun (congrFun f23 i) j) k⟩

/-- **`3 ⊗ 3 ⊗ 3`: the totally antisymmetric singlet is invariant under `U ⊗ U ⊗ U`.** -/
theorem flavourBaryonSinglet_invariant (U : FlavourMat) {T : FlavourTensor3}
    (hT : T ∈ flavourBaryonSinglet) :
    flavourBaryonAct U T ∈ flavourBaryonSinglet := by
  have e12 : flavourSwap12 T = -T := by funext i j k; exact (hT i j k).1
  have e23 : flavourSwap23 T = -T := by funext i j k; exact (hT i j k).2
  have f12 : flavourSwap12 (flavourBaryonAct U T) = -flavourBaryonAct U T := by
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourSwap12, LinearMap.comp_apply, e12,
      map_neg]
  have f23 : flavourSwap23 (flavourBaryonAct U T) = -flavourBaryonAct U T := by
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourSwap23, LinearMap.comp_apply, e23,
      map_neg]
  intro i j k
  exact ⟨congrFun (congrFun (congrFun f12 i) j) k, congrFun (congrFun (congrFun f23 i) j) k⟩

/-- **`3 ⊗ 3 ⊗ 3`: the mixed-symmetry part is invariant under `U ⊗ U ⊗ U`.** -/
theorem flavourMixed_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourMixed) :
    flavourBaryonAct U T ∈ flavourMixed := by
  obtain ⟨hS, hA⟩ := hT
  refine ⟨?_, ?_⟩
  · change flavourSymmetrizer (flavourBaryonAct U T) = 0
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourSymmetrizer, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hS, map_zero]
  · change flavourAntisymmetrizer (flavourBaryonAct U T) = 0
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourAntisymmetrizer, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hA, map_zero]

/-- The five non-trivial permutations of a totally symmetric tensor. -/
theorem flavourDecuplet_perms {T : FlavourTensor3} (hT : T ∈ flavourDecuplet) (i j k : Fin 3) :
    T j i k = T i j k ∧ T i k j = T i j k ∧ T k j i = T i j k ∧ T j k i = T i j k ∧
      T k i j = T i j k := by
  have h1 : ∀ a b c, T b a c = T a b c := fun a b c => (hT a b c).1
  have h2 : ∀ a b c, T a c b = T a b c := fun a b c => (hT a b c).2
  refine ⟨h1 i j k, h2 i j k, ?_, ?_, ?_⟩
  · rw [h1 j k i, h2 j i k, h1 i j k]
  · rw [h2 j i k, h1 i j k]
  · rw [h1 i k j, h2 i j k]

/-- The five non-trivial permutations of a totally antisymmetric tensor. -/
theorem flavourBaryonSinglet_perms {T : FlavourTensor3} (hT : T ∈ flavourBaryonSinglet)
    (i j k : Fin 3) :
    T j i k = -T i j k ∧ T i k j = -T i j k ∧ T k j i = -T i j k ∧ T j k i = T i j k ∧
      T k i j = T i j k := by
  have h1 : ∀ a b c, T b a c = -T a b c := fun a b c => (hT a b c).1
  have h2 : ∀ a b c, T a c b = -T a b c := fun a b c => (hT a b c).2
  refine ⟨h1 i j k, h2 i j k, ?_, ?_, ?_⟩
  · rw [h1 j k i, h2 j i k, h1 i j k, neg_neg]
  · rw [h2 j i k, h1 i j k, neg_neg]
  · rw [h1 i k j, h2 i j k, neg_neg]

theorem flavourSymmetrizer_mem (T : FlavourTensor3) : flavourSymmetrizer T ∈ flavourDecuplet := by
  intro i j k
  simp only [flavourSymmetrizer_apply]
  constructor <;> ring

theorem flavourAntisymmetrizer_mem (T : FlavourTensor3) :
    flavourAntisymmetrizer T ∈ flavourBaryonSinglet := by
  intro i j k
  simp only [flavourAntisymmetrizer_apply]
  constructor <;> ring

theorem flavourSymmetrizer_of_mem_decuplet {T : FlavourTensor3} (hT : T ∈ flavourDecuplet) :
    flavourSymmetrizer T = T := by
  funext i j k
  obtain ⟨e1, e2, e3, e4, e5⟩ := flavourDecuplet_perms hT i j k
  rw [flavourSymmetrizer_apply]
  linear_combination (1 / 6 : ℂ) * (e1 + e2 + e3 + e4 + e5)

theorem flavourAntisymmetrizer_of_mem_decuplet {T : FlavourTensor3} (hT : T ∈ flavourDecuplet) :
    flavourAntisymmetrizer T = 0 := by
  funext i j k
  obtain ⟨e1, e2, e3, e4, e5⟩ := flavourDecuplet_perms hT i j k
  rw [flavourAntisymmetrizer_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]
  linear_combination (1 / 6 : ℂ) * (-e1 - e2 - e3 + e4 + e5)

theorem flavourSymmetrizer_of_mem_singlet {T : FlavourTensor3} (hT : T ∈ flavourBaryonSinglet) :
    flavourSymmetrizer T = 0 := by
  funext i j k
  obtain ⟨e1, e2, e3, e4, e5⟩ := flavourBaryonSinglet_perms hT i j k
  rw [flavourSymmetrizer_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]
  linear_combination (1 / 6 : ℂ) * (e1 + e2 + e3 + e4 + e5)

theorem flavourAntisymmetrizer_of_mem_singlet {T : FlavourTensor3}
    (hT : T ∈ flavourBaryonSinglet) : flavourAntisymmetrizer T = T := by
  funext i j k
  obtain ⟨e1, e2, e3, e4, e5⟩ := flavourBaryonSinglet_perms hT i j k
  rw [flavourAntisymmetrizer_apply]
  linear_combination (1 / 6 : ℂ) * (-e1 - e2 - e3 + e4 + e5)

/-- The decuplet and the totally antisymmetric singlet meet only in `0`. -/
theorem disjoint_flavourDecuplet_flavourBaryonSinglet :
    Disjoint flavourDecuplet flavourBaryonSinglet := by
  rw [Submodule.disjoint_def]
  intro T hD hS
  rw [← flavourSymmetrizer_of_mem_decuplet hD, flavourSymmetrizer_of_mem_singlet hS]

/-- **`3 ⊗ 3 ⊗ 3 = 10 ⊕ 1 ⊕ (mixed)`.** -/
theorem isCompl_flavourMixed :
    IsCompl (flavourDecuplet ⊔ flavourBaryonSinglet) flavourMixed := by
  constructor
  · rw [Submodule.disjoint_def]
    intro T hDS hM
    obtain ⟨d, hd, s, hs, rfl⟩ := Submodule.mem_sup.mp hDS
    obtain ⟨hMS, hMA⟩ := hM
    have h1 := LinearMap.mem_ker.mp hMS
    have h2 := LinearMap.mem_ker.mp hMA
    rw [map_add, flavourSymmetrizer_of_mem_decuplet hd, flavourSymmetrizer_of_mem_singlet hs,
      add_zero] at h1
    rw [map_add, flavourAntisymmetrizer_of_mem_decuplet hd,
      flavourAntisymmetrizer_of_mem_singlet hs, zero_add] at h2
    rw [h1, h2, add_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro T
    rw [Submodule.mem_sup]
    refine ⟨flavourSymmetrizer T + flavourAntisymmetrizer T,
      Submodule.add_mem_sup (flavourSymmetrizer_mem T) (flavourAntisymmetrizer_mem T),
      T - flavourSymmetrizer T - flavourAntisymmetrizer T, ⟨?_, ?_⟩, by abel⟩
    · change flavourSymmetrizer _ = 0
      rw [map_sub, map_sub, flavourSymmetrizer_of_mem_decuplet (flavourSymmetrizer_mem T),
        flavourSymmetrizer_of_mem_singlet (flavourAntisymmetrizer_mem T)]
      abel
    · change flavourAntisymmetrizer _ = 0
      rw [map_sub, map_sub, flavourAntisymmetrizer_of_mem_decuplet (flavourSymmetrizer_mem T),
        flavourAntisymmetrizer_of_mem_singlet (flavourAntisymmetrizer_mem T)]
      abel

/-- Index of the sorted triple `(i, j, k)` among the ten weakly increasing triples. -/
def flavourDecupletIdx : Fin 3 → Fin 3 → Fin 3 → Fin 10 :=
  ![![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]], ![![1, 3, 4], ![3, 6, 7], ![4, 7, 8]],
    ![![2, 4, 5], ![4, 7, 8], ![5, 8, 9]]]

/-- The ten weakly increasing triples `(r₁ n, r₂ n, r₃ n)`. -/
def flavourDecupletRep1 : Fin 10 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 2]
def flavourDecupletRep2 : Fin 10 → Fin 3 := ![0, 0, 0, 1, 1, 2, 1, 1, 2, 2]
def flavourDecupletRep3 : Fin 10 → Fin 3 := ![0, 1, 2, 1, 2, 2, 1, 2, 2, 2]

/-- A symmetric tensor from its ten independent components. -/
def flavourDecupletEmb : (Fin 10 → ℂ) →ₗ[ℂ] FlavourTensor3 where
  toFun c i j k := c (flavourDecupletIdx i j k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flavourDecupletIdx_rep (n : Fin 10) :
    flavourDecupletIdx (flavourDecupletRep1 n) (flavourDecupletRep2 n) (flavourDecupletRep3 n) =
      n := by
  revert n; decide

theorem flavourDecupletEmb_injective : Function.Injective flavourDecupletEmb := by
  intro c d h
  funext n
  have := congrFun (congrFun (congrFun h (flavourDecupletRep1 n)) (flavourDecupletRep2 n))
    (flavourDecupletRep3 n)
  simpa [flavourDecupletEmb, flavourDecupletIdx_rep] using this

theorem range_flavourDecupletEmb : LinearMap.range flavourDecupletEmb = flavourDecuplet := by
  ext T
  constructor
  · rintro ⟨c, rfl⟩ i j k
    have h1 : ∀ i j k : Fin 3, flavourDecupletIdx j i k = flavourDecupletIdx i j k := by decide
    have h2 : ∀ i j k : Fin 3, flavourDecupletIdx i k j = flavourDecupletIdx i j k := by decide
    exact ⟨congrArg c (h1 i j k), congrArg c (h2 i j k)⟩
  · intro hT
    refine ⟨fun n => T (flavourDecupletRep1 n) (flavourDecupletRep2 n) (flavourDecupletRep3 n), ?_⟩
    have h1 : ∀ a b c, T b a c = T a b c := fun a b c => (hT a b c).1
    have h2 : ∀ a b c, T a c b = T a b c := fun a b c => (hT a b c).2
    funext i j k
    change T _ _ _ = T i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [flavourDecupletIdx, flavourDecupletRep1, flavourDecupletRep2, flavourDecupletRep3] <;>
      first
        | (rw [h1]; done)
        | (rw [h2]; done)
        | (rw [h1, h2]; done)
        | (rw [h2, h1]; done)
        | rw [h1, h2, h1]

/-- **The decuplet has dimension 10.** -/
theorem finrank_flavourDecuplet : finrank ℂ flavourDecuplet = 10 := by
  rw [← range_flavourDecupletEmb, LinearMap.finrank_range_of_inj flavourDecupletEmb_injective,
    finrank_fin_fun]

/-- A totally antisymmetric tensor with `T₀₁₂ = 1`: the antisymmetrized `6 δ_{i0} δ_{j1} δ_{k2}`. -/
noncomputable def flavourBaryonSingletGen : FlavourTensor3 :=
  flavourAntisymmetrizer fun i j k => if i = 0 ∧ j = 1 ∧ k = 2 then 6 else 0

theorem flavourBaryonSinglet_eq_span :
    flavourBaryonSinglet = Submodule.span ℂ {flavourBaryonSingletGen} := by
  apply le_antisymm
  · intro T hT
    obtain ⟨e1, e2, e3, e4, e5⟩ := flavourBaryonSinglet_perms hT 0 1 2
    have hz1 : ∀ a c, T a a c = 0 := fun a c => CharZero.eq_neg_self_iff.mp ((hT a a c).1)
    have hz2 : ∀ a b, T a b b = 0 := fun a b => CharZero.eq_neg_self_iff.mp ((hT a b b).2)
    have hz3 : ∀ a b, T a b a = 0 := fun a b => by
      have h := (hT a b a).2
      rw [hz1] at h
      exact neg_eq_zero.mp h.symm
    refine Submodule.mem_span_singleton.mpr ⟨T 0 1 2, ?_⟩
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [flavourBaryonSingletGen, flavourAntisymmetrizer_apply, hz1, hz2, hz3, e1, e2, e3, e4,
        e5]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact flavourAntisymmetrizer_mem _

theorem flavourBaryonSingletGen_ne_zero : flavourBaryonSingletGen ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h 0) 1) 2
  simp [flavourBaryonSingletGen, flavourAntisymmetrizer_apply] at this

/-- **The totally antisymmetric part of `3 ⊗ 3 ⊗ 3` has dimension 1.** -/
theorem finrank_flavourBaryonSinglet : finrank ℂ flavourBaryonSinglet = 1 := by
  rw [flavourBaryonSinglet_eq_span]
  exact finrank_span_singleton flavourBaryonSingletGen_ne_zero

theorem finrank_flavourTensor3 : finrank ℂ FlavourTensor3 = 27 := by
  simp [Module.finrank_pi_fintype]

/-- **The mixed-symmetry part of `3 ⊗ 3 ⊗ 3` has dimension 16.** -/
theorem finrank_flavourMixed : finrank ℂ flavourMixed = 16 := by
  have h := Submodule.finrank_add_eq_of_isCompl isCompl_flavourMixed
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq flavourDecuplet flavourBaryonSinglet
  rw [disjoint_iff.mp disjoint_flavourDecuplet_flavourBaryonSinglet, finrank_bot,
    finrank_flavourDecuplet, finrank_flavourBaryonSinglet] at hsup
  rw [finrank_flavourTensor3] at h
  omega

/-! ### The two mixed-symmetry octets -/

/-- Tensors symmetric in the first two indices. -/
def flavourSym12 : Submodule ℂ FlavourTensor3 where
  carrier := {T | ∀ i j k, T j i k = T i j k}
  add_mem' := by
    intro T S hT hS i j k
    simp only [Pi.add_apply, hT i j k, hS i j k]
  zero_mem' := by intro i j k; simp
  smul_mem' := by
    intro z T hT i j k
    simp only [Pi.smul_apply, hT i j k]

/-- Tensors antisymmetric in the first two indices. -/
def flavourAnti12 : Submodule ℂ FlavourTensor3 where
  carrier := {T | ∀ i j k, T j i k = -T i j k}
  add_mem' := by
    intro T S hT hS i j k
    simp only [Pi.add_apply, hT i j k, hS i j k, neg_add]
  zero_mem' := by intro i j k; simp
  smul_mem' := by
    intro z T hT i j k
    simp only [Pi.smul_apply, hT i j k, smul_neg]

/-- The mixed-symmetry octet symmetric in the first two indices. -/
noncomputable def flavourMixedS : Submodule ℂ FlavourTensor3 := flavourMixed ⊓ flavourSym12

/-- The mixed-symmetry octet antisymmetric in the first two indices. -/
noncomputable def flavourMixedA : Submodule ℂ FlavourTensor3 := flavourMixed ⊓ flavourAnti12

theorem flavourSym12_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourSym12) :
    flavourBaryonAct U T ∈ flavourSym12 := by
  have e12 : flavourSwap12 T = T := by funext i j k; exact hT i j k
  have f12 : flavourSwap12 (flavourBaryonAct U T) = flavourBaryonAct U T := by
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourSwap12, LinearMap.comp_apply, e12]
  intro i j k
  exact congrFun (congrFun (congrFun f12 i) j) k

theorem flavourAnti12_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourAnti12) :
    flavourBaryonAct U T ∈ flavourAnti12 := by
  have e12 : flavourSwap12 T = -T := by funext i j k; exact hT i j k
  have f12 : flavourSwap12 (flavourBaryonAct U T) = -flavourBaryonAct U T := by
    rw [← LinearMap.comp_apply, ← flavourBaryonAct_flavourSwap12, LinearMap.comp_apply, e12,
      map_neg]
  intro i j k
  exact congrFun (congrFun (congrFun f12 i) j) k

/-- **`3 ⊗ 3 ⊗ 3`: the mixed octet symmetric in the first pair is invariant.** -/
theorem flavourMixedS_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourMixedS) :
    flavourBaryonAct U T ∈ flavourMixedS :=
  ⟨flavourMixed_invariant U hT.1, flavourSym12_invariant U hT.2⟩

/-- **`3 ⊗ 3 ⊗ 3`: the mixed octet antisymmetric in the first pair is invariant.** -/
theorem flavourMixedA_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourMixedA) :
    flavourBaryonAct U T ∈ flavourMixedA :=
  ⟨flavourMixed_invariant U hT.1, flavourAnti12_invariant U hT.2⟩

theorem flavourAntisymmetrizer_of_mem_sym12 {T : FlavourTensor3} (hT : T ∈ flavourSym12) :
    flavourAntisymmetrizer T = 0 := by
  funext i j k
  rw [flavourAntisymmetrizer_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]
  linear_combination (1 / 6 : ℂ) * (-(hT i j k) - hT j k i + hT i k j)

theorem flavourSymmetrizer_of_mem_anti12 {T : FlavourTensor3} (hT : T ∈ flavourAnti12) :
    flavourSymmetrizer T = 0 := by
  funext i j k
  rw [flavourSymmetrizer_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply]
  linear_combination (1 / 6 : ℂ) * (hT i j k + hT j k i + hT i k j)

theorem flavourDecuplet_le_sym12 : flavourDecuplet ≤ flavourSym12 :=
  fun _ hT i j k => (hT i j k).1

theorem flavourBaryonSinglet_le_anti12 : flavourBaryonSinglet ≤ flavourAnti12 :=
  fun _ hT i j k => (hT i j k).1

theorem flavourDecuplet_sup_mixedS : flavourDecuplet ⊔ flavourMixedS = flavourSym12 := by
  apply le_antisymm
  · exact sup_le flavourDecuplet_le_sym12 inf_le_right
  · intro T hT
    rw [Submodule.mem_sup]
    have hST : flavourSymmetrizer T ∈ flavourSym12 :=
      flavourDecuplet_le_sym12 (flavourSymmetrizer_mem T)
    refine ⟨flavourSymmetrizer T, flavourSymmetrizer_mem T, T - flavourSymmetrizer T,
      ⟨⟨?_, ?_⟩, Submodule.sub_mem _ hT hST⟩, by abel⟩
    · change flavourSymmetrizer _ = 0
      rw [map_sub, flavourSymmetrizer_of_mem_decuplet (flavourSymmetrizer_mem T), sub_self]
    · change flavourAntisymmetrizer _ = 0
      rw [map_sub, flavourAntisymmetrizer_of_mem_sym12 hT,
        flavourAntisymmetrizer_of_mem_sym12 hST, sub_self]

theorem disjoint_flavourDecuplet_mixedS : Disjoint flavourDecuplet flavourMixedS := by
  rw [Submodule.disjoint_def]
  intro T hD hM
  rw [← flavourSymmetrizer_of_mem_decuplet hD]
  exact LinearMap.mem_ker.mp hM.1.1

theorem flavourBaryonSinglet_sup_mixedA :
    flavourBaryonSinglet ⊔ flavourMixedA = flavourAnti12 := by
  apply le_antisymm
  · exact sup_le flavourBaryonSinglet_le_anti12 inf_le_right
  · intro T hT
    rw [Submodule.mem_sup]
    have hAT : flavourAntisymmetrizer T ∈ flavourAnti12 :=
      flavourBaryonSinglet_le_anti12 (flavourAntisymmetrizer_mem T)
    refine ⟨flavourAntisymmetrizer T, flavourAntisymmetrizer_mem T,
      T - flavourAntisymmetrizer T, ⟨⟨?_, ?_⟩, Submodule.sub_mem _ hT hAT⟩, by abel⟩
    · change flavourSymmetrizer _ = 0
      rw [map_sub, flavourSymmetrizer_of_mem_anti12 hT,
        flavourSymmetrizer_of_mem_anti12 hAT, sub_self]
    · change flavourAntisymmetrizer _ = 0
      rw [map_sub, flavourAntisymmetrizer_of_mem_singlet (flavourAntisymmetrizer_mem T), sub_self]

theorem disjoint_flavourBaryonSinglet_mixedA : Disjoint flavourBaryonSinglet flavourMixedA := by
  rw [Submodule.disjoint_def]
  intro T hS hM
  rw [← flavourAntisymmetrizer_of_mem_singlet hS]
  exact LinearMap.mem_ker.mp hM.1.2

theorem isCompl_flavourSym12_anti12 : IsCompl flavourSym12 flavourAnti12 := by
  constructor
  · rw [Submodule.disjoint_def]
    intro T hS hA
    funext i j k
    have h2 : (2 : ℂ) * T i j k = 0 := by
      have := hS i j k; rw [hA i j k] at this
      linear_combination -this
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro T
    rw [Submodule.mem_sup]
    refine ⟨fun i j k => (T i j k + T j i k) / 2, ?_, fun i j k => (T i j k - T j i k) / 2, ?_, ?_⟩
    · intro i j k; ring
    · intro i j k; ring
    · funext i j k; simp only [Pi.add_apply]; ring

/-- Index of the unordered pair `{i, j}` among the six pairs. -/
def flavourPairIdx : Fin 3 → Fin 3 → Fin 6 := ![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]]

/-- The six weakly increasing pairs `(p₁ n, p₂ n)`. -/
private def flavourPairRep1 : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]
private def flavourPairRep2 : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 2]

/-- A tensor symmetric in its first two indices from its eighteen independent components. -/
def flavourSym12Emb : (Fin 6 → Fin 3 → ℂ) →ₗ[ℂ] FlavourTensor3 where
  toFun c i j k := c (flavourPairIdx i j) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flavourSym12Emb_injective : Function.Injective flavourSym12Emb := by
  have hrep : ∀ n : Fin 6, flavourPairIdx (flavourPairRep1 n) (flavourPairRep2 n) = n := by decide
  intro c d h
  funext n k
  have := congrFun (congrFun (congrFun h (flavourPairRep1 n)) (flavourPairRep2 n)) k
  simpa [flavourSym12Emb, hrep] using this

theorem range_flavourSym12Emb : LinearMap.range flavourSym12Emb = flavourSym12 := by
  ext T
  constructor
  · rintro ⟨c, rfl⟩ i j k
    have h1 : ∀ i j : Fin 3, flavourPairIdx j i = flavourPairIdx i j := by decide
    exact congrFun (congrArg c (h1 i j)) k
  · intro hT
    refine ⟨fun n k => T (flavourPairRep1 n) (flavourPairRep2 n) k, ?_⟩
    funext i j k
    change T _ _ k = T i j k
    fin_cases i <;> fin_cases j <;> simp [flavourPairIdx, flavourPairRep1, flavourPairRep2] <;>
      exact hT _ _ k

theorem finrank_flavourSym12 : finrank ℂ flavourSym12 = 18 := by
  rw [← range_flavourSym12Emb, LinearMap.finrank_range_of_inj flavourSym12Emb_injective]
  simp [Module.finrank_pi_fintype]

theorem finrank_flavourAnti12 : finrank ℂ flavourAnti12 = 9 := by
  have h := Submodule.finrank_add_eq_of_isCompl isCompl_flavourSym12_anti12
  rw [finrank_flavourSym12, finrank_flavourTensor3] at h
  omega

/-- **The symmetric-in-first-pair mixed octet has dimension 8.** -/
theorem finrank_flavourMixedS : finrank ℂ flavourMixedS = 8 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq flavourDecuplet flavourMixedS
  rw [flavourDecuplet_sup_mixedS, disjoint_iff.mp disjoint_flavourDecuplet_mixedS, finrank_bot,
    finrank_flavourSym12, finrank_flavourDecuplet] at h
  omega

/-- **The antisymmetric-in-first-pair mixed octet has dimension 8.** -/
theorem finrank_flavourMixedA : finrank ℂ flavourMixedA = 8 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq flavourBaryonSinglet flavourMixedA
  rw [flavourBaryonSinglet_sup_mixedA, disjoint_iff.mp disjoint_flavourBaryonSinglet_mixedA,
    finrank_bot, finrank_flavourAnti12, finrank_flavourBaryonSinglet] at h
  omega

/-- **The mixed part is the direct sum of the two octets: `16 = 8 ⊕ 8`.** -/
theorem flavourMixedS_sup_mixedA : flavourMixedS ⊔ flavourMixedA = flavourMixed := by
  apply le_antisymm
  · exact sup_le inf_le_left inf_le_left
  · intro T hT
    obtain ⟨hTS, hTA⟩ := hT
    have hS0 := LinearMap.mem_ker.mp hTS
    have hA0 := LinearMap.mem_ker.mp hTA
    -- the swapped tensor is again killed by both projectors
    have hS' : flavourSymmetrizer (flavourSwap12 T) = 0 := by
      rw [← hS0]; funext i j k
      simp only [flavourSymmetrizer_apply]
      change (1 / 6 : ℂ) * (T j i k + T i j k + T k i j + T j k i + T k j i + T i k j) = _
      ring
    have hA' : flavourAntisymmetrizer (flavourSwap12 T) = 0 := by
      have : flavourAntisymmetrizer (flavourSwap12 T) = -flavourAntisymmetrizer T := by
        funext i j k
        simp only [flavourAntisymmetrizer_apply, Pi.neg_apply]
        change (1 / 6 : ℂ) * (T j i k - T i j k - T k i j - T j k i + T k j i + T i k j) = _
        ring
      rw [this, hA0, neg_zero]
    rw [Submodule.mem_sup]
    refine ⟨(1 / 2 : ℂ) • (T + flavourSwap12 T), ⟨⟨?_, ?_⟩, ?_⟩,
      (1 / 2 : ℂ) • (T - flavourSwap12 T), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change flavourSymmetrizer _ = 0; rw [map_smul, map_add, hS0, hS', add_zero, smul_zero]
    · change flavourAntisymmetrizer _ = 0; rw [map_smul, map_add, hA0, hA', add_zero, smul_zero]
    · intro i j k; change (1 / 2 : ℂ) * (T j i k + T i j k) = (1 / 2 : ℂ) * (T i j k + T j i k)
      ring
    · change flavourSymmetrizer _ = 0; rw [map_smul, map_sub, hS0, hS', sub_zero, smul_zero]
    · change flavourAntisymmetrizer _ = 0; rw [map_smul, map_sub, hA0, hA', sub_zero, smul_zero]
    · intro i j k
      change (1 / 2 : ℂ) * (T j i k - T i j k) = -((1 / 2 : ℂ) * (T i j k - T j i k))
      ring
    · rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ T,
        smul_smul]
      norm_num

/-- The two mixed octets meet only in `0`. -/
theorem disjoint_flavourMixedS_mixedA : Disjoint flavourMixedS flavourMixedA :=
  isCompl_flavourSym12_anti12.disjoint.mono inf_le_right inf_le_right

end Coelestis.ParticlePhysics
