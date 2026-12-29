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
* Irreducibility (appended block R-PP03). A finite torus `diag(i^a, i^b, i^(3a+3b))` of `SU(3)`
  separates all weights modulo 4, so averaging its 16 actions against a character projects an
  invariant subspace onto each weight component (`fw*Proj_mem`). A non-zero invariant `W` thus
  contains a weight vector; the cyclic permutation, a signed exchange and the matrices `W₁₂`,
  `W₂₃` with entries `(1 ± i)/2` (as in the PP-04 draft) move it to a generator (`E₀₁` for the
  octet, `E₀₀` for the sextet, `uuu` for the decuplet), and further moves and projections give a
  basis. The triplet uses sign matrices only; `3̄` follows from it through the ε-map
  (`U [v]_ε Uᵀ = [Ū v]_ε`). `Φ(A)_{abk} = (ε A_k)_{ab}` is equivariant by the same cofactor law,
  lands in `M_A` because the antisymmetrizer of `Φ(A)` is a multiple of `tr A`, and is injective;
  `Ψ(T)_{abk} = T_{kba} + T_{kab}` is a combination of index permutations, lands in `M_S`, and its
  kernel on `M_A` is totally antisymmetric, hence zero. Equal dimensions `8` make both onto, and an
  equivariant injection carries irreducibility over (`fw_transfer`), which gives `M_A` and `M_S`.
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

lemma flavourSymmetrizer_apply (T : FlavourTensor3) (i j k : Fin 3) :
    flavourSymmetrizer T i j k =
      (1 / 6 : ℂ) * (T i j k + T j i k + T i k j + T k j i + T j k i + T k i j) := rfl

lemma flavourAntisymmetrizer_apply (T : FlavourTensor3) (i j k : Fin 3) :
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

/-- A tensor symmetric in its first two indices from its eighteen independent components. -/
def flavourSym12Emb : (Fin 6 → Fin 3 → ℂ) →ₗ[ℂ] FlavourTensor3 where
  toFun c i j k := c (flavourPairIdx i j) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ## Irreducibility and the octet isomorphisms

`FlavourIrreducible act V`: `V` is non-zero and every subspace of `V` invariant under `act U` for all
`U ∈ SU(3)` is `0` or `V`. The adjoint representation of `SU(3)` (complexified) is the meson
octet: traceless matrices with `A ↦ U A U†`. The intertwiners are `Φ(A)_{abk} = Σ_j ε_{abj} A_{kj}`
(adjoint → `M_A`) and `Ψ(T)_{abk} = T_{kba} + T_{kab}` (`M_A → M_S`). -/

/-- Irreducibility of an `SU(3)` action on a subspace. -/
def FlavourIrreducible {X : Type} [AddCommGroup X] [Module ℂ X]
    (act : FlavourMat → X → X) (V : Submodule ℂ X) : Prop :=
  V ≠ ⊥ ∧ ∀ W : Submodule ℂ X, W ≤ V →
    (∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, act U x ∈ W) → W = ⊥ ∨ W = V

/-- The intertwiner from the adjoint representation (the meson octet) to `M_A`:
`Φ(A)_{abk} = Σ_j ε_{abj} A_{kj}`, the ε-map applied to the rows of `A`. -/
def flavourOctetToMixedA : FlavourMat →ₗ[ℂ] FlavourTensor3 where
  toFun A a b k := flavourEpsMat (fun j => A k j) a b
  map_add' A B := by
    funext a b k
    fin_cases a <;> fin_cases b <;> simp [flavourEpsMat] <;> ring
  map_smul' z A := by
    funext a b k
    fin_cases a <;> fin_cases b <;> simp [flavourEpsMat]

/-- The intertwiner from `M_A` to `M_S`: `Ψ(T)_{abk} = T_{kba} + T_{kab}`. -/
def flavourMixedAToMixedS : FlavourTensor3 →ₗ[ℂ] FlavourTensor3 where
  toFun T a b k := T k b a + T k a b
  map_add' T S := by
    funext a b k
    simp only [Pi.add_apply]; ring
  map_smul' z T := by
    funext a b k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The six weakly increasing pairs `(p₁ n, p₂ n)`. -/
private def flavourPairRep1 : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]
private def flavourPairRep2 : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 2]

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

-- ==== appended: R-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace Coelestis.ParticlePhysics

open Matrix Module

open Complex

/-! ### M0 · explicit elements of `SU(3)` -/

private lemma fw_mem_su3 {U : FlavourMat} (h₁ : U * star U = 1) (h₂ : U.det = 1) :
    U ∈ specialUnitaryGroup (Fin 3) ℂ :=
  mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr h₁, h₂⟩

/-- Entry-by-entry evaluation of a `3 × 3` complex matrix identity (as in the PP-04 draft). -/
local macro "mat3" : tactic =>
  `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> (try ring_nf) <;>
    (try simp [Complex.I_sq]) <;> (try ring_nf)))

/-- Determinant evaluation of a `3 × 3` complex matrix (as in the PP-04 draft). -/
local macro "det3" : tactic =>
  `(tactic| (simp [Matrix.det_fin_three] <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;>
    (try ring_nf)))

/-- The cyclic permutation `e₀ ↦ e₁ ↦ e₂ ↦ e₀`. -/
private def fwC : FlavourMat := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
/-- The signed exchange `e₀ ↦ -e₁`, `e₁ ↦ -e₀`, `e₂ ↦ -e₂`. -/
private def fwS : FlavourMat := !![0, -1, 0; -1, 0, 0; 0, 0, -1]
/-- `W₁₂` of the PP-04 draft. -/
private noncomputable def fwW12 : FlavourMat :=
  !![(1 + I) / 2, (1 - I) / 2, 0; (1 - I) / 2, (1 + I) / 2, 0; 0, 0, -I]
/-- `W₂₃` of the PP-04 draft. -/
private noncomputable def fwW23 : FlavourMat :=
  !![-I, 0, 0; 0, (1 + I) / 2, (1 - I) / 2; 0, (1 - I) / 2, (1 + I) / 2]

private lemma fwC_mem : fwC ∈ specialUnitaryGroup (Fin 3) ℂ :=
  fw_mem_su3 (by unfold fwC; mat3) (by unfold fwC; det3)
private lemma fwS_mem : fwS ∈ specialUnitaryGroup (Fin 3) ℂ :=
  fw_mem_su3 (by unfold fwS; mat3) (by unfold fwS; det3)
private lemma fwW12_mem : fwW12 ∈ specialUnitaryGroup (Fin 3) ℂ :=
  fw_mem_su3 (by unfold fwW12; mat3) (by unfold fwW12; det3)
private lemma fwW23_mem : fwW23 ∈ specialUnitaryGroup (Fin 3) ℂ :=
  fw_mem_su3 (by unfold fwW23; mat3) (by unfold fwW23; det3)

/-- Sign matrix: `+1` at `k`, `-1` elsewhere. -/
private def fwSign (k : Fin 3) : FlavourMat := diagonal fun i => if i = k then 1 else -1

private lemma fwSign_mem (k : Fin 3) : fwSign k ∈ specialUnitaryGroup (Fin 3) ℂ := by
  refine fw_mem_su3 ?_ ?_
  · rw [fwSign, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext i; fin_cases k <;> fin_cases i <;> simp
  · rw [fwSign, det_diagonal, Fin.prod_univ_three]; fin_cases k <;> simp

/-! ### M1 · character sums -/

private lemma fw_sum_I_pow (K : ℕ) :
    ∑ a ∈ Finset.range 4, I ^ (a * K) = if 4 ∣ K then 4 else 0 := by
  have hK : I ^ K = I ^ (K % 4) := by
    conv_lhs => rw [← Nat.mod_add_div K 4]
    rw [pow_add, pow_mul, I_pow_four, one_pow, mul_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_comm _ K, pow_mul, hK,
    Nat.dvd_iff_mod_eq_zero]
  have h4 : K % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize K % 4 = r at h4 ⊢
  interval_cases r <;> norm_num [pow_succ, I_sq]

private lemma fw_double_sum (K₁ K₂ : ℕ) :
    ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4, I ^ (a * K₁) * I ^ (b * K₂) =
      if 4 ∣ K₁ ∧ 4 ∣ K₂ then 16 else 0 := by
  rw [← Finset.sum_mul_sum, fw_sum_I_pow, fw_sum_I_pow]
  split_ifs <;> simp_all
  norm_num

/-! ### M0 · the finite torus `diag(i^a, i^b, i^(3a+3b))` -/

private def fwα : Fin 3 → ℕ := ![1, 0, 3]
private def fwβ : Fin 3 → ℕ := ![0, 1, 3]

private noncomputable def fwTorus (a b : ℕ) : FlavourMat :=
  diagonal fun i => I ^ (a * fwα i + b * fwβ i)

private lemma fw_I_pow_mul_star (n : ℕ) : I ^ n * star (I ^ n) = 1 := by
  rw [star_pow, ← mul_pow, star_def, conj_I]; simp

private lemma fw_star_I_pow (n : ℕ) : star (I ^ n) = I ^ (3 * n) := by
  rw [star_pow, pow_mul, star_def, conj_I]
  congr 1
  rw [pow_succ, pow_two, I_mul_I]; ring

private lemma fwTorus_mem (a b : ℕ) : fwTorus a b ∈ specialUnitaryGroup (Fin 3) ℂ := by
  refine fw_mem_su3 ?_ ?_
  · rw [fwTorus, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext i
    simp only [Pi.star_apply]
    exact fw_I_pow_mul_star _
  · rw [fwTorus, det_diagonal, Fin.prod_univ_three]
    simp only [fwα, fwβ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    rw [← pow_add, ← pow_add]
    have : a * 1 + b * 0 + (a * 0 + b * 1) + (a * 3 + b * 3) = 4 * (a + b) := by ring
    rw [this, pow_mul, I_pow_four, one_pow]

/-! ### M2 · weight projections -/

/-- Exponent pair of a matrix entry under `A ↦ U A U†`. -/
private def fwMesA (i j : Fin 3) : ℕ := fwα i + 3 * fwα j
private def fwMesB (i j : Fin 3) : ℕ := fwβ i + 3 * fwβ j
/-- Exponent pair of a matrix entry under `A ↦ U A Uᵀ`. -/
private def fwDiqA (i j : Fin 3) : ℕ := fwα i + fwα j
private def fwDiqB (i j : Fin 3) : ℕ := fwβ i + fwβ j
/-- Exponent pair of a tensor entry under `U ⊗ U ⊗ U`. -/
private def fwBarA (i j k : Fin 3) : ℕ := fwα i + fwα j + fwα k
private def fwBarB (i j k : Fin 3) : ℕ := fwβ i + fwβ j + fwβ k

/-- Weight projection on `3 ⊗ 3̄`. -/
private noncomputable def fwMesProj (A₀ B₀ : ℕ) (X : FlavourMat) : FlavourMat :=
  Matrix.of fun i j => if 4 ∣ fwMesA i j + 3 * A₀ ∧ 4 ∣ fwMesB i j + 3 * B₀ then X i j else 0

/-- Weight projection on `3 ⊗ 3`. -/
private noncomputable def fwDiqProj (A₀ B₀ : ℕ) (X : FlavourMat) : FlavourMat :=
  Matrix.of fun i j => if 4 ∣ fwDiqA i j + 3 * A₀ ∧ 4 ∣ fwDiqB i j + 3 * B₀ then X i j else 0

/-- Weight projection on `3 ⊗ 3 ⊗ 3`. -/
private noncomputable def fwBarProj (A₀ B₀ : ℕ) (T : FlavourTensor3) : FlavourTensor3 :=
  fun i j k => if 4 ∣ fwBarA i j k + 3 * A₀ ∧ 4 ∣ fwBarB i j k + 3 * B₀ then T i j k else 0

/-- The scalar identity behind every projection. -/
private lemma fw_avg_scalar (A B A₀ B₀ : ℕ) (x : ℂ)
    (f : ℕ → ℕ → ℂ) (hf : ∀ a b, f a b = I ^ (a * A + b * B)) :
    (if 4 ∣ A + 3 * A₀ ∧ 4 ∣ B + 3 * B₀ then x else 0) =
      (1 / 16 : ℂ) * ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
        (I ^ (a * (3 * A₀)) * I ^ (b * (3 * B₀))) * (f a b * x) := by
  have hterm : ∀ a b, (I ^ (a * (3 * A₀)) * I ^ (b * (3 * B₀))) * (f a b * x) =
      (I ^ (a * (A + 3 * A₀)) * I ^ (b * (B + 3 * B₀))) * x := by
    intro a b
    rw [hf]
    have : a * (A + 3 * A₀) = a * A + a * (3 * A₀) := by ring
    have h' : b * (B + 3 * B₀) = b * B + b * (3 * B₀) := by ring
    rw [this, h', pow_add, pow_add, pow_add]; ring
  simp only [hterm, ← Finset.sum_mul, fw_double_sum]
  split_ifs <;> ring

private lemma fwMes_diag (d : Fin 3 → ℂ) (X : FlavourMat) (i j : Fin 3) :
    flavourMesonAct (diagonal d) X i j = d i * star (d j) * X i j := by
  rw [flavourMesonAct, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
  simp only [Pi.star_apply]; ring

private lemma fwDiq_diag (d : Fin 3 → ℂ) (X : FlavourMat) (i j : Fin 3) :
    flavourDiquarkAct (diagonal d) X i j = d i * d j * X i j := by
  rw [flavourDiquarkAct, diagonal_transpose, mul_diagonal, diagonal_mul]; ring

private lemma fwBar_diag (d : Fin 3 → ℂ) (T : FlavourTensor3) (i j k : Fin 3) :
    flavourBaryonAct (diagonal d) T i j k = d i * d j * d k * T i j k := by
  simp [flavourBaryonAct, diagonal_apply, ite_mul, Finset.sum_ite_eq]

private lemma fwMesProj_mem {W : Submodule ℂ FlavourMat}
    (hW : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, flavourMesonAct U x ∈ W)
    {X : FlavourMat} (hX : X ∈ W) (A₀ B₀ : ℕ) : fwMesProj A₀ B₀ X ∈ W := by
  have key : fwMesProj A₀ B₀ X = (1 / 16 : ℂ) • ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
      (I ^ (a * (3 * A₀)) * I ^ (b * (3 * B₀))) • flavourMesonAct (fwTorus a b) X := by
    ext i j
    simp only [fwMesProj, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      fwTorus, fwMes_diag]
    refine fw_avg_scalar (fwMesA i j) (fwMesB i j) A₀ B₀ (X i j) _ fun a b => ?_
    rw [fw_star_I_pow, ← pow_add]; congr 1; simp only [fwMesA, fwMesB]; ring
  rw [key]
  exact W.smul_mem _ (W.sum_mem fun a _ => W.sum_mem fun b _ =>
    W.smul_mem _ (hW _ (fwTorus_mem a b) _ hX))

private lemma fwDiqProj_mem {W : Submodule ℂ FlavourMat}
    (hW : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, flavourDiquarkAct U x ∈ W)
    {X : FlavourMat} (hX : X ∈ W) (A₀ B₀ : ℕ) : fwDiqProj A₀ B₀ X ∈ W := by
  have key : fwDiqProj A₀ B₀ X = (1 / 16 : ℂ) • ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
      (I ^ (a * (3 * A₀)) * I ^ (b * (3 * B₀))) • flavourDiquarkAct (fwTorus a b) X := by
    ext i j
    simp only [fwDiqProj, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      fwTorus, fwDiq_diag]
    refine fw_avg_scalar (fwDiqA i j) (fwDiqB i j) A₀ B₀ (X i j) _ fun a b => ?_
    rw [← pow_add]; congr 1; simp only [fwDiqA, fwDiqB]; ring
  rw [key]
  exact W.smul_mem _ (W.sum_mem fun a _ => W.sum_mem fun b _ =>
    W.smul_mem _ (hW _ (fwTorus_mem a b) _ hX))

private lemma fwBarProj_mem {W : Submodule ℂ FlavourTensor3}
    (hW : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, flavourBaryonAct U x ∈ W)
    {T : FlavourTensor3} (hT : T ∈ W) (A₀ B₀ : ℕ) : fwBarProj A₀ B₀ T ∈ W := by
  have key : fwBarProj A₀ B₀ T = (1 / 16 : ℂ) • ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range 4,
      (I ^ (a * (3 * A₀)) * I ^ (b * (3 * B₀))) • flavourBaryonAct (fwTorus a b) T := by
    funext i j k
    simp only [fwBarProj, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, fwTorus, fwBar_diag]
    refine fw_avg_scalar (fwBarA i j k) (fwBarB i j k) A₀ B₀ (T i j k) _ fun a b => ?_
    rw [← pow_add, ← pow_add]; congr 1; simp only [fwBarA, fwBarB]; ring
  rw [key]
  exact W.smul_mem _ (W.sum_mem fun a _ => W.sum_mem fun b _ =>
    W.smul_mem _ (hW _ (fwTorus_mem a b) _ hT))

/-! ### M3 · transfer of irreducibility along an equivariant injection -/

private theorem fw_transfer {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] {actX : FlavourMat → X → X} {actY : FlavourMat → Y → Y}
    {V : Submodule ℂ X} {V' : Submodule ℂ Y} (φ : X →ₗ[ℂ] Y)
    (hV : FlavourIrreducible actX V)
    (hinv : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ V, actX U x ∈ V)
    (hmap : V.map φ = V') (hinj : ∀ x ∈ V, φ x = 0 → x = 0)
    (hequiv : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∃ U' ∈ specialUnitaryGroup (Fin 3) ℂ,
      ∀ x ∈ V, φ (actX U x) = actY U' (φ x)) :
    FlavourIrreducible actY V' := by
  refine ⟨fun h => hV.1 ?_, fun W' hW' hinvW' => ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    have hφ : φ x ∈ V' := hmap ▸ Submodule.mem_map_of_mem hx
    rw [h, Submodule.mem_bot] at hφ
    exact (Submodule.mem_bot ℂ).mpr (hinj x hx hφ)
  · let W : Submodule ℂ X := V ⊓ W'.comap φ
    have hWinv : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, actX U x ∈ W := by
      intro U hU x hx
      refine ⟨hinv U hU x hx.1, ?_⟩
      obtain ⟨U', hU', h⟩ := hequiv U hU
      show φ (actX U x) ∈ W'
      rw [h x hx.1]
      exact hinvW' U' hU' _ hx.2
    rcases hV.2 W inf_le_left hWinv with h | h
    · left
      rw [eq_bot_iff]
      intro y hy
      have hy' : y ∈ V.map φ := hmap ▸ hW' hy
      obtain ⟨x, hx, rfl⟩ := hy'
      have hxW : x ∈ W := ⟨hx, hy⟩
      rw [h, Submodule.mem_bot] at hxW
      rw [hxW, map_zero]
      exact zero_mem _
    · right
      refine le_antisymm hW' ?_
      rw [← hmap]
      rintro y ⟨x, hx, rfl⟩
      have hxW : x ∈ W := h ▸ hx
      exact hxW.2

/-! ### M4 · the fundamental triplet -/

private def fwE3 (k : Fin 3) : Fin 3 → ℂ := fun j => if k = j then 1 else 0

private lemma fw_sign_mulVec (k : Fin 3) (v : Fin 3 → ℂ) :
    v + fwSign k *ᵥ v = (2 * v k) • fwE3 k := by
  funext j
  fin_cases k <;> fin_cases j <;>
    simp [fwSign, fwE3, mulVec, dotProduct, diagonal_apply] <;> ring

private lemma fw_C_mulVec (k : Fin 3) : fwC *ᵥ fwE3 k = fwE3 (k + 1) := by
  funext j
  fin_cases k <;> fin_cases j <;> simp [fwC, fwE3, mulVec, dotProduct]

/-- **The quark triplet `3` (`v ↦ U v` on `ℂ³`) is irreducible.** -/
theorem flavourTriplet_irreducible :
    FlavourIrreducible (fun U v => U *ᵥ v) (⊤ : Submodule ℂ (Fin 3 → ℂ)) := by
  refine ⟨top_ne_bot, fun W _ hW => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (funext h)
  have hek : fwE3 k ∈ W := by
    have h1 : v + fwSign k *ᵥ v ∈ W := W.add_mem hv (hW _ (fwSign_mem k) v hv)
    rw [fw_sign_mulVec] at h1
    have h2 := W.smul_mem (2 * v k)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hk), one_smul] at h2
  have hstep : ∀ m, fwE3 m ∈ W → fwE3 (m + 1) ∈ W := fun m hm => by
    rw [← fw_C_mulVec]; exact hW _ fwC_mem _ hm
  have hall : ∀ j, fwE3 j ∈ W := by
    intro j
    have h1 := hstep k hek
    have h2 := hstep _ h1
    fin_cases k <;> fin_cases j <;> simpa using ‹_›
  refine eq_top_iff.mpr fun w _ => ?_
  have hw : w = ∑ j, w j • fwE3 j := by
    funext i; fin_cases i <;> simp [fwE3]
  rw [hw]
  exact W.sum_mem fun j _ => W.smul_mem _ (hall j)

/-! ### M5 · the antitriplet -/

private lemma fw_map_star_mem {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ) :
    U.map star ∈ specialUnitaryGroup (Fin 3) ℂ := by
  have hu : U * star U = 1 := flavour_mul_star_self hU
  have hd : U.det = 1 := (mem_specialUnitaryGroup_iff.mp hU).2
  refine fw_mem_su3 ?_ ?_
  · have : U.map star * star (U.map star) = (U * star U).map star := by
      ext i j
      simp [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply]
    rw [this, hu]; simp
  · have := (starRingEnd ℂ).map_det U
    rw [hd, map_one] at this
    rw [show U.map star = (starRingEnd ℂ).mapMatrix U from rfl, ← this]

/-- **The antitriplet `3̄` (antisymmetric `3 ⊗ 3`, `A ↦ U A Uᵀ`) is irreducible.** -/
theorem flavourAntitriplet_irreducible :
    FlavourIrreducible flavourDiquarkAct flavourAntitriplet := by
  refine fw_transfer flavourEpsMatLin flavourTriplet_irreducible (fun _ _ _ _ => trivial)
    (by rw [Submodule.map_top]; exact range_flavourEpsMatLin)
    (fun x _ hx => flavourEpsMat_injective (hx.trans (map_zero flavourEpsMatLin).symm))
    fun U hU => ⟨U.map star, fw_map_star_mem hU, fun v _ => ?_⟩
  show flavourEpsMat (U *ᵥ v) = flavourDiquarkAct (U.map star) (flavourEpsMat v)
  rw [flavourDiquarkAct_flavourEpsMat (fw_map_star_mem hU), Matrix.map_map]
  congr 2; ext i j; simp

/-! ### M6 · the meson octet -/

private def fwE (p q : Fin 3) : FlavourMat := Matrix.of fun i j => if i = p ∧ j = q then 1 else 0

private lemma fwMes_E (U : FlavourMat) (p q : Fin 3) :
    flavourMesonAct U (fwE p q) = Matrix.of fun i j => U i p * star (U j q) := by
  ext i j
  fin_cases p <;> fin_cases q <;>
    simp [flavourMesonAct, fwE, Matrix.mul_apply, Fin.sum_univ_three]

private lemma fwMes_C_E (p q : Fin 3) : flavourMesonAct fwC (fwE p q) = fwE (p + 1) (q + 1) := by
  rw [fwMes_E]; ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;> simp [fwC, fwE]

/-- The index exchange `0 ↔ 1` realized by `fwS`. -/
private def fwσ : Fin 3 → Fin 3 := ![1, 0, 2]

private lemma fwMes_S_E (p q : Fin 3) : flavourMesonAct fwS (fwE p q) = fwE (fwσ p) (fwσ q) := by
  rw [fwMes_E]; ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;> simp [fwS, fwE, fwσ]

private lemma fwMesProj_offdiag (X : FlavourMat) (p q : Fin 3) (hpq : p ≠ q) :
    fwMesProj (fwMesA p q) (fwMesB p q) X = X p q • fwE p q := by
  ext i j
  fin_cases p <;> fin_cases q <;> (try exact absurd rfl hpq) <;> fin_cases i <;> fin_cases j <;>
    simp [fwMesProj, fwE, fwMesA, fwMesB, fwα, fwβ, Nat.dvd_iff_mod_eq_zero]

private lemma fwMes_sub (U A B : FlavourMat) :
    flavourMesonAct U (A - B) = flavourMesonAct U A - flavourMesonAct U B := by
  simp [flavourMesonAct, Matrix.mul_sub, Matrix.sub_mul]

private lemma fwW12_E01 : flavourMesonAct fwW12 (fwE 0 1) =
    (I / 2) • (fwE 0 0 - fwE 1 1) + (1 / 2 : ℂ) • (fwE 0 1 + fwE 1 0) := by
  rw [fwMes_E]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fwW12, fwE, map_div₀, conj_I, map_ofNat] <;> ring_nf <;> simp [I_sq] <;> ring_nf

section Octet

variable {W : Submodule ℂ FlavourMat}
  (hW : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, flavourMesonAct U x ∈ W)
include hW

private lemma fw_octet_E_of_entry {X : FlavourMat} (hX : X ∈ W) {p q : Fin 3} (hpq : p ≠ q)
    (hx : X p q ≠ 0) : fwE p q ∈ W := by
  have h := W.smul_mem (X p q)⁻¹ (fwMesProj_mem hW hX (fwMesA p q) (fwMesB p q))
  rwa [fwMesProj_offdiag X p q hpq, smul_smul, inv_mul_cancel₀ hx, one_smul] at h

private lemma fw_octet_C (p q p' q' : Fin 3) (hp : p' = p + 1) (hq : q' = q + 1)
    (h : fwE p q ∈ W) : fwE p' q' ∈ W := by
  subst hp hq; rw [← fwMes_C_E]; exact hW _ fwC_mem _ h

private lemma fw_octet_S (p q p' q' : Fin 3) (hp : p' = fwσ p) (hq : q' = fwσ q)
    (h : fwE p q ∈ W) : fwE p' q' ∈ W := by
  subst hp hq; rw [← fwMes_S_E]; exact hW _ fwS_mem _ h

private lemma fw_octet_E01 {p q : Fin 3} (hpq : p ≠ q) (h : fwE p q ∈ W) : fwE 0 1 ∈ W := by
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact h
  · exact fw_octet_C hW 2 0 0 1 (by decide) (by decide) (fw_octet_C hW 1 2 2 0 (by decide)
      (by decide) (fw_octet_S hW 0 2 1 2 (by decide) (by decide) h))
  · exact fw_octet_S hW 1 0 0 1 (by decide) (by decide) h
  · exact absurd rfl hpq
  · exact fw_octet_C hW 2 0 0 1 (by decide) (by decide) (fw_octet_C hW 1 2 2 0 (by decide)
      (by decide) h)
  · exact fw_octet_C hW 2 0 0 1 (by decide) (by decide) h
  · exact fw_octet_C hW 2 0 0 1 (by decide) (by decide) (fw_octet_S hW 2 1 2 0 (by decide)
      (by decide) h)
  · exact absurd rfl hpq

private lemma fw_octet_le (h01 : fwE 0 1 ∈ W) : flavourOctet ≤ W := by
  have h12 : fwE 1 2 ∈ W := fw_octet_C hW 0 1 1 2 (by decide) (by decide) h01
  have h20 : fwE 2 0 ∈ W := fw_octet_C hW 1 2 2 0 (by decide) (by decide) h12
  have h10 : fwE 1 0 ∈ W := fw_octet_S hW 0 1 1 0 (by decide) (by decide) h01
  have h02 : fwE 0 2 ∈ W := fw_octet_S hW 1 2 0 2 (by decide) (by decide) h12
  have h21 : fwE 2 1 ∈ W := fw_octet_S hW 2 0 2 1 (by decide) (by decide) h20
  have hD01 : fwE 0 0 - fwE 1 1 ∈ W := by
    have hw := hW _ fwW12_mem _ h01
    rw [fwW12_E01] at hw
    have := W.smul_mem (-2 * I) (W.sub_mem hw (W.smul_mem (1 / 2 : ℂ) (W.add_mem h01 h10)))
    convert this using 1
    rw [add_sub_cancel_right, smul_smul]
    have : -2 * I * (I / 2) = 1 := by ring_nf; simp [I_sq]
    rw [this, one_smul]
  have hD12 : fwE 1 1 - fwE 2 2 ∈ W := by
    have := hW _ fwC_mem _ hD01
    rwa [fwMes_sub, fwMes_C_E, fwMes_C_E] at this
  intro A hA
  have htr : A 0 0 + A 1 1 + A 2 2 = 0 := by
    have : Matrix.trace A = 0 := hA
    rwa [Matrix.trace_fin_three] at this
  have hA' : A = A 0 1 • fwE 0 1 + A 1 2 • fwE 1 2 + A 2 0 • fwE 2 0 + A 1 0 • fwE 1 0 +
      A 0 2 • fwE 0 2 + A 2 1 • fwE 2 1 + A 0 0 • (fwE 0 0 - fwE 1 1) +
      (A 0 0 + A 1 1) • (fwE 1 1 - fwE 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fwE]
    linear_combination htr
  rw [hA']
  refine W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
    ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> exact W.smul_mem _ ‹_›

end Octet

/-- **The meson octet `8` (traceless matrices, `A ↦ U A U†`, the complexified adjoint
representation of `SU(3)`) is irreducible.** -/
theorem flavourOctet_irreducible : FlavourIrreducible flavourMesonAct flavourOctet := by
  refine ⟨fun h => ?_, fun W hWV hW => ?_⟩
  · have := finrank_flavourOctet
    rw [h, finrank_bot] at this
    exact absurd this (by norm_num)
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hXo : X ∈ flavourOctet := hWV hX
  have htr : X 0 0 + X 1 1 + X 2 2 = 0 := by
    have : Matrix.trace X = 0 := hXo
    rwa [Matrix.trace_fin_three] at this
  have hoff : ∃ p q : Fin 3, p ≠ q ∧ fwE p q ∈ W := by
    by_cases hx : ∃ p q : Fin 3, p ≠ q ∧ X p q ≠ 0
    · obtain ⟨p, q, hpq, hx⟩ := hx
      exact ⟨p, q, hpq, fw_octet_E_of_entry hW hX hpq hx⟩
    push Not at hx
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℂ, X = diagonal ![a, b, c] :=
      ⟨X 0 0, X 1 1, X 2 2, by ext i j; fin_cases i <;> fin_cases j <;> simp [hx]⟩
    simp only [diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at htr
    by_cases h01 : a = b
    · by_cases h12 : b = c
      · exfalso; apply hX0
        have h0 : a = 0 := by linear_combination (1 / 3 : ℂ) * htr + (2 / 3 : ℂ) * h01 +
            (1 / 3 : ℂ) * h12
        subst h01 h12 h0
        simp
      · refine ⟨1, 2, by decide, fw_octet_E_of_entry hW (hW _ fwW23_mem _ hX) (by decide) ?_⟩
        have hv : flavourMesonAct fwW23 (diagonal ![a, b, c]) 1 2 = I / 2 * (b - c) := by
          simp [flavourMesonAct, fwW23, Matrix.mul_apply, Fin.sum_univ_three, map_div₀, conj_I,
            map_ofNat, vecMul_diagonal]
          ring_nf; simp [I_sq]; ring_nf
        rw [hv]
        exact mul_ne_zero (by simp [I_ne_zero]) (sub_ne_zero.mpr h12)
    · refine ⟨0, 1, by decide, fw_octet_E_of_entry hW (hW _ fwW12_mem _ hX) (by decide) ?_⟩
      have hv : flavourMesonAct fwW12 (diagonal ![a, b, c]) 0 1 = I / 2 * (a - b) := by
        simp [flavourMesonAct, fwW12, Matrix.mul_apply, Fin.sum_univ_three, map_div₀, conj_I,
          map_ofNat, vecMul_diagonal]
        ring_nf; simp [I_sq]; ring_nf
      rw [hv]
      exact mul_ne_zero (by simp [I_ne_zero]) (sub_ne_zero.mpr h01)
  obtain ⟨p, q, hpq, h⟩ := hoff
  exact le_antisymm hWV (fw_octet_le hW (fw_octet_E01 hW hpq h))

/-! ### M9–M11 · the intertwiners and the mixed octets -/

private lemma fw_map_eq {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] (φ : X →ₗ[ℂ] Y) {V : Submodule ℂ X} {V' : Submodule ℂ Y}
    [FiniteDimensional ℂ V'] (hmaps : ∀ x ∈ V, φ x ∈ V') (hinj : ∀ x ∈ V, φ x = 0 → x = 0)
    (hdim : finrank ℂ V = finrank ℂ V') : V.map φ = V' := by
  have hle : V.map φ ≤ V' := by
    rintro _ ⟨x, hx, rfl⟩; exact hmaps x hx
  have hinj' : Function.Injective (φ.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext (hinj x x.2 hx))
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj', hdim]

private lemma fw_bijOn {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] (φ : X →ₗ[ℂ] Y) {V : Submodule ℂ X} {V' : Submodule ℂ Y}
    (hmaps : ∀ x ∈ V, φ x ∈ V') (hinj : ∀ x ∈ V, φ x = 0 → x = 0) (hmap : V.map φ = V') :
    Set.BijOn φ V V' := by
  refine ⟨fun x hx => hmaps x hx, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
  · have := hinj (x - y) (V.sub_mem hx hy) (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp this
  · rw [← hmap] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩

/-- **The adjoint-to-`M_A` map is `SU(3)`-equivariant** (it needs `det U = 1`). -/
theorem flavourOctetToMixedA_equivariant {U : FlavourMat}
    (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ) (A : FlavourMat) :
    flavourOctetToMixedA (flavourMesonAct U A) =
      flavourBaryonAct U (flavourOctetToMixedA A) := by
  have hrow : ∀ k, (fun j => flavourMesonAct U A k j) =
      U.map star *ᵥ (fun j => (U * A) k j) := by
    intro k; funext j
    simp only [flavourMesonAct, Matrix.mul_apply, mulVec, dotProduct, Matrix.map_apply,
      Matrix.star_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  funext a b k
  change flavourEpsMat (fun j => flavourMesonAct U A k j) a b = _
  rw [hrow k, ← flavourDiquarkAct_flavourEpsMat hU]
  simp only [flavourDiquarkAct, flavourBaryonAct, flavourOctetToMixedA, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]
  simp [flavourEpsMat]
  ring

private lemma fw_octetToMixedA_mem {A : FlavourMat} (hA : A ∈ flavourOctet) :
    flavourOctetToMixedA A ∈ flavourMixedA := by
  have htr : A 0 0 + A 1 1 + A 2 2 = 0 := by
    have : Matrix.trace A = 0 := hA
    rwa [Matrix.trace_fin_three] at this
  have hanti : flavourOctetToMixedA A ∈ flavourAnti12 := by
    intro i j k
    have h := flavourEpsMat_mem_flavourAntitriplet (fun l => A k l)
    have h' := congrFun (congrFun h i) j
    simp only [transpose_apply, Matrix.neg_apply] at h'
    exact h'
  refine ⟨⟨flavourSymmetrizer_of_mem_anti12 hanti, ?_⟩, hanti⟩
  change flavourAntisymmetrizer (flavourOctetToMixedA A) = 0
  funext i j k
  rw [flavourAntisymmetrizer_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [flavourOctetToMixedA, flavourEpsMat] <;>
    first | linear_combination (2 : ℂ) * htr | linear_combination (-2 : ℂ) * htr

private lemma fw_octetToMixedA_inj (A : FlavourMat) (h : flavourOctetToMixedA A = 0) : A = 0 := by
  ext k j
  have hk : flavourEpsMat (fun l => A k l) = flavourEpsMat 0 := by
    ext a b
    have := congrFun (congrFun (congrFun h a) b) k
    simp only [flavourOctetToMixedA, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [this]
    fin_cases a <;> fin_cases b <;> simp [flavourEpsMat]
  have := congrFun (flavourEpsMat_injective hk) j
  simpa using this

private lemma fw_octet_map : flavourOctet.map flavourOctetToMixedA = flavourMixedA :=
  fw_map_eq _ (fun _ hA => fw_octetToMixedA_mem hA) (fun A _ h => fw_octetToMixedA_inj A h)
    (by rw [finrank_flavourOctet, finrank_flavourMixedA])

/-- **The adjoint representation and `M_A` are isomorphic**: `Φ` maps the octet bijectively onto
`M_A` (equivariance: `flavourOctetToMixedA_equivariant`). -/
theorem bijOn_flavourOctetToMixedA :
    Set.BijOn flavourOctetToMixedA (flavourOctet : Set FlavourMat)
      (flavourMixedA : Set FlavourTensor3) :=
  fw_bijOn _ (fun _ hA => fw_octetToMixedA_mem hA) (fun A _ h => fw_octetToMixedA_inj A h)
    fw_octet_map

/-- **The `M_A`-to-`M_S` map commutes with `U ⊗ U ⊗ U` for every `U`.** -/
theorem flavourMixedAToMixedS_equivariant (U : FlavourMat) (T : FlavourTensor3) :
    flavourMixedAToMixedS (flavourBaryonAct U T) =
      flavourBaryonAct U (flavourMixedAToMixedS T) := by
  funext a b k
  simp only [flavourMixedAToMixedS, flavourBaryonAct, LinearMap.coe_mk, AddHom.coe_mk,
    Fin.sum_univ_three]
  ring

private lemma fw_mixedAToMixedS_mem {T : FlavourTensor3} (hT : T ∈ flavourMixedA) :
    flavourMixedAToMixedS T ∈ flavourMixedS := by
  obtain ⟨⟨hS, -⟩, -⟩ := hT
  change flavourSymmetrizer T = 0 at hS
  refine ⟨⟨?_, ?_⟩, fun i j k => ?_⟩
  · change flavourSymmetrizer (flavourMixedAToMixedS T) = 0
    funext i j k
    have h := congrFun (congrFun (congrFun hS i) j) k
    rw [flavourSymmetrizer_apply] at h ⊢
    simp only [flavourMixedAToMixedS, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h ⊢
    linear_combination 2 * h
  · change flavourAntisymmetrizer (flavourMixedAToMixedS T) = 0
    funext i j k
    rw [flavourAntisymmetrizer_apply]
    simp only [flavourMixedAToMixedS, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    ring
  · simp only [flavourMixedAToMixedS, LinearMap.coe_mk, AddHom.coe_mk]
    ring

private lemma fw_mixedAToMixedS_inj {T : FlavourTensor3} (hT : T ∈ flavourMixedA)
    (h : flavourMixedAToMixedS T = 0) : T = 0 := by
  obtain ⟨⟨-, hA⟩, hanti⟩ := hT
  change flavourAntisymmetrizer T = 0 at hA
  have hsing : T ∈ flavourBaryonSinglet := by
    intro i j k
    refine ⟨hanti i j k, ?_⟩
    have := congrFun (congrFun (congrFun h j) k) i
    simp only [flavourMixedAToMixedS, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    linear_combination this
  rw [← flavourAntisymmetrizer_of_mem_singlet hsing, hA]

private lemma fw_mixedA_map : flavourMixedA.map flavourMixedAToMixedS = flavourMixedS :=
  fw_map_eq _ (fun _ hT => fw_mixedAToMixedS_mem hT) (fun _ hT h => fw_mixedAToMixedS_inj hT h)
    (by rw [finrank_flavourMixedA, finrank_flavourMixedS])

/-- **`M_A` and `M_S` are isomorphic**: `Ψ` maps `M_A` bijectively onto `M_S` (equivariance:
`flavourMixedAToMixedS_equivariant`). -/
theorem bijOn_flavourMixedAToMixedS :
    Set.BijOn flavourMixedAToMixedS (flavourMixedA : Set FlavourTensor3)
      (flavourMixedS : Set FlavourTensor3) :=
  fw_bijOn _ (fun _ hT => fw_mixedAToMixedS_mem hT) (fun _ hT h => fw_mixedAToMixedS_inj hT h)
    fw_mixedA_map

/-- **The adjoint representation and `M_S` are isomorphic**: `Ψ ∘ Φ` is an equivariant bijection
of the octet onto `M_S`. -/
theorem flavourOctet_iso_mixedS :
    Set.BijOn (flavourMixedAToMixedS ∘ₗ flavourOctetToMixedA) (flavourOctet : Set FlavourMat)
        (flavourMixedS : Set FlavourTensor3) ∧
      ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ A : FlavourMat,
        (flavourMixedAToMixedS ∘ₗ flavourOctetToMixedA) (flavourMesonAct U A) =
          flavourBaryonAct U ((flavourMixedAToMixedS ∘ₗ flavourOctetToMixedA) A) := by
  refine ⟨?_, fun U hU A => ?_⟩
  · rw [LinearMap.coe_comp]
    exact bijOn_flavourMixedAToMixedS.comp bijOn_flavourOctetToMixedA
  · simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [flavourOctetToMixedA_equivariant hU, flavourMixedAToMixedS_equivariant]

/-- **The mixed octet `M_A` is irreducible.** -/
theorem flavourMixedA_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourMixedA :=
  fw_transfer flavourOctetToMixedA flavourOctet_irreducible
    (fun _ hU _ hx => flavourOctet_invariant hU hx) fw_octet_map
    (fun A _ h => fw_octetToMixedA_inj A h)
    fun U hU => ⟨U, hU, fun A _ => flavourOctetToMixedA_equivariant hU A⟩

/-- **The mixed octet `M_S` is irreducible.** -/
theorem flavourMixedS_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourMixedS :=
  fw_transfer flavourMixedAToMixedS flavourMixedA_irreducible
    (fun U _ _ hx => flavourMixedA_invariant U hx) fw_mixedA_map
    (fun _ hT h => fw_mixedAToMixedS_inj hT h)
    fun U hU => ⟨U, hU, fun T _ => flavourMixedAToMixedS_equivariant U T⟩

/-! ### M7 · the diquark sextet -/

private lemma fwDiq_E (U : FlavourMat) (p q : Fin 3) :
    flavourDiquarkAct U (fwE p q) = Matrix.of fun i j => U i p * U j q := by
  ext i j
  fin_cases p <;> fin_cases q <;>
    simp [flavourDiquarkAct, fwE, Matrix.mul_apply, Fin.sum_univ_three]

private lemma fwDiq_C_E (p q : Fin 3) : flavourDiquarkAct fwC (fwE p q) = fwE (p + 1) (q + 1) := by
  rw [fwDiq_E]; ext i j
  fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;> simp [fwC, fwE]

private lemma fwDiq_add (U A B : FlavourMat) :
    flavourDiquarkAct U (A + B) = flavourDiquarkAct U A + flavourDiquarkAct U B := by
  simp [flavourDiquarkAct, Matrix.mul_add, Matrix.add_mul]

private lemma fwDiqProj_diag (X : FlavourMat) (p : Fin 3) :
    fwDiqProj (fwDiqA p p) (fwDiqB p p) X = X p p • fwE p p := by
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
    simp [fwDiqProj, fwE, fwDiqA, fwDiqB, fwα, fwβ, Nat.dvd_iff_mod_eq_zero]

private lemma fwDiqProj_off (X : FlavourMat) (hs : ∀ i j, X j i = X i j) (p q : Fin 3)
    (hpq : p ≠ q) : fwDiqProj (fwDiqA p q) (fwDiqB p q) X = X p q • (fwE p q + fwE q p) := by
  ext i j
  fin_cases p <;> fin_cases q <;> (try exact absurd rfl hpq) <;> fin_cases i <;> fin_cases j <;>
    simp [fwDiqProj, fwE, fwDiqA, fwDiqB, fwα, fwβ, Nat.dvd_iff_mod_eq_zero] <;>
    exact hs _ _

private lemma fwW12_diq_E00 : flavourDiquarkAct fwW12 (fwE 0 0) =
    (I / 2) • (fwE 0 0 - fwE 1 1) + (1 / 2 : ℂ) • (fwE 0 1 + fwE 1 0) := by
  rw [fwDiq_E]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fwW12, fwE] <;> ring_nf <;> simp [I_sq] <;> ring_nf

private lemma fwW12_diq_B01 : flavourDiquarkAct fwW12 (fwE 0 1 + fwE 1 0) = fwE 0 0 + fwE 1 1 := by
  rw [fwDiq_add, fwDiq_E, fwDiq_E]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fwW12, fwE] <;> ring_nf <;> simp [I_sq] <;> ring_nf

section Sextet

variable {W : Submodule ℂ FlavourMat}
  (hW : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, flavourDiquarkAct U x ∈ W)
include hW

private lemma fw_sextet_C (p q p' q' : Fin 3) (hp : p' = p + 1) (hq : q' = q + 1)
    (h : fwE p q ∈ W) : fwE p' q' ∈ W := by
  subst hp hq; rw [← fwDiq_C_E]; exact hW _ fwC_mem _ h

private lemma fw_sextet_C2 (p q p' q' : Fin 3) (hp : p' = p + 1) (hq : q' = q + 1)
    (h : fwE p q + fwE q p ∈ W) : fwE p' q' + fwE q' p' ∈ W := by
  subst hp hq; rw [← fwDiq_C_E, ← fwDiq_C_E, ← fwDiq_add]; exact hW _ fwC_mem _ h

private lemma fw_sextet_E00_of_B01 (h : fwE 0 1 + fwE 1 0 ∈ W) : fwE 0 0 ∈ W := by
  have h1 := hW _ fwW12_mem _ h
  rw [fwW12_diq_B01] at h1
  have h2 := fwDiqProj_mem hW h1 (fwDiqA 0 0) (fwDiqB 0 0)
  rw [fwDiqProj_diag] at h2
  simpa [fwE] using h2

private lemma fw_sextet_le (h00 : fwE 0 0 ∈ W) : flavourSextet ≤ W := by
  have h11 : fwE 1 1 ∈ W := fw_sextet_C hW 0 0 1 1 (by decide) (by decide) h00
  have h22 : fwE 2 2 ∈ W := fw_sextet_C hW 1 1 2 2 (by decide) (by decide) h11
  have h01 : fwE 0 1 + fwE 1 0 ∈ W := by
    have hw := hW _ fwW12_mem _ h00
    rw [fwW12_diq_E00] at hw
    have := W.smul_mem (2 : ℂ) (W.sub_mem hw (W.smul_mem (I / 2) (W.sub_mem h00 h11)))
    convert this using 1
    rw [add_sub_cancel_left, smul_smul]; norm_num
  have h12 : fwE 1 2 + fwE 2 1 ∈ W := fw_sextet_C2 hW 0 1 1 2 (by decide) (by decide) h01
  have h20 : fwE 2 0 + fwE 0 2 ∈ W := fw_sextet_C2 hW 1 2 2 0 (by decide) (by decide) h12
  intro A hA
  have hs : ∀ i j, A j i = A i j := fun i j => congrFun (congrFun hA i) j
  have hA' : A = A 0 0 • fwE 0 0 + A 1 1 • fwE 1 1 + A 2 2 • fwE 2 2 +
      A 0 1 • (fwE 0 1 + fwE 1 0) + A 1 2 • (fwE 1 2 + fwE 2 1) +
      A 2 0 • (fwE 2 0 + fwE 0 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fwE] <;> exact hs _ _
  rw [hA']
  refine W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact W.smul_mem _ ‹_›

end Sextet

/-- **The diquark sextet `6` (symmetric matrices, `A ↦ U A Uᵀ`) is irreducible.** -/
theorem flavourSextet_irreducible : FlavourIrreducible flavourDiquarkAct flavourSextet := by
  refine ⟨fun h => ?_, fun W hWV hW => ?_⟩
  · have := finrank_flavourSextet
    rw [h, finrank_bot] at this
    exact absurd this (by norm_num)
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hs : ∀ i j, X j i = X i j := fun i j => congrFun (congrFun (hWV hX) i) j
  refine le_antisymm hWV (fw_sextet_le hW ?_)
  by_cases hd : ∃ p, X p p ≠ 0
  · obtain ⟨p, hp⟩ := hd
    have hE : fwE p p ∈ W := by
      have h := W.smul_mem (X p p)⁻¹ (fwDiqProj_mem hW hX (fwDiqA p p) (fwDiqB p p))
      rwa [fwDiqProj_diag, smul_smul, inv_mul_cancel₀ hp, one_smul] at h
    fin_cases p
    · exact hE
    · exact fw_sextet_C hW 2 2 0 0 (by decide) (by decide)
        (fw_sextet_C hW 1 1 2 2 (by decide) (by decide) hE)
    · exact fw_sextet_C hW 2 2 0 0 (by decide) (by decide) hE
  push Not at hd
  obtain ⟨p, q, hpq, hx⟩ : ∃ p q : Fin 3, p ≠ q ∧ X p q ≠ 0 := by
    by_contra h
    push Not at h
    apply hX0
    ext i j
    by_cases hij : i = j
    · subst hij; exact hd i
    · exact h i j hij
  have hB : fwE p q + fwE q p ∈ W := by
    have h := W.smul_mem (X p q)⁻¹ (fwDiqProj_mem hW hX (fwDiqA p q) (fwDiqB p q))
    rwa [fwDiqProj_off X hs p q hpq, smul_smul, inv_mul_cancel₀ hx, one_smul] at h
  apply fw_sextet_E00_of_B01 hW
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact hB
  · have := fw_sextet_C2 hW 0 2 1 0 (by decide) (by decide) hB
    rwa [add_comm] at this
  · rwa [add_comm] at hB
  · exact absurd rfl hpq
  · exact fw_sextet_C2 hW 2 0 0 1 (by decide) (by decide)
      (fw_sextet_C2 hW 1 2 2 0 (by decide) (by decide) hB)
  · have := fw_sextet_C2 hW 2 0 0 1 (by decide) (by decide) hB
    exact this
  · have h' : fwE 1 2 + fwE 2 1 ∈ W := by rwa [add_comm] at hB
    exact fw_sextet_C2 hW 2 0 0 1 (by decide) (by decide)
      (fw_sextet_C2 hW 1 2 2 0 (by decide) (by decide) h')
  · exact absurd rfl hpq

/-! ### M8 · the baryon decuplet -/

/-- The decuplet basis tensor of the class `m` (indicator of the index triples of content `m`). -/
private def fwB (m : Fin 10) : FlavourTensor3 :=
  fun i j k => if flavourDecupletIdx i j k = m then 1 else 0

private def fwRA (m : Fin 10) : ℕ :=
  fwBarA (flavourDecupletRep1 m) (flavourDecupletRep2 m) (flavourDecupletRep3 m)
private def fwRB (m : Fin 10) : ℕ :=
  fwBarB (flavourDecupletRep1 m) (flavourDecupletRep2 m) (flavourDecupletRep3 m)

private lemma fw_dec_cond (i j k : Fin 3) (m : Fin 10) :
    (4 ∣ fwBarA i j k + 3 * fwRA m ∧ 4 ∣ fwBarB i j k + 3 * fwRB m) ↔
      flavourDecupletIdx i j k = m := by
  revert i j k m
  decide

private lemma fw_idx_zero {i j k : Fin 3} (h : flavourDecupletIdx i j k = 0) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  revert i j k
  decide

private lemma fwB_eq (m : Fin 10) : fwB m = flavourDecupletEmb (Pi.single m 1) := by
  funext i j k
  simp [fwB, flavourDecupletEmb, Pi.single_apply]

private lemma fwB_mem (m : Fin 10) : fwB m ∈ flavourDecuplet := by
  rw [fwB_eq, ← range_flavourDecupletEmb]; exact LinearMap.mem_range_self _ _

private lemma fw_dec_proj {T : FlavourTensor3} (hT : T ∈ flavourDecuplet) (m : Fin 10) :
    fwBarProj (fwRA m) (fwRB m) T =
      T (flavourDecupletRep1 m) (flavourDecupletRep2 m) (flavourDecupletRep3 m) • fwB m := by
  rw [← range_flavourDecupletEmb] at hT
  obtain ⟨c, rfl⟩ := hT
  funext i j k
  simp only [fwBarProj, fw_dec_cond, Pi.smul_apply, smul_eq_mul, fwB]
  change _ = c (flavourDecupletIdx _ _ _) * _
  rw [flavourDecupletIdx_rep]
  split_ifs with h
  · change c (flavourDecupletIdx i j k) = _; rw [h, mul_one]
  · rw [mul_zero]

private lemma fw_proj_zero (T : FlavourTensor3) :
    fwBarProj (fwRA 0) (fwRB 0) T = T 0 0 0 • fwB 0 := by
  funext i j k
  simp only [fwBarProj, fw_dec_cond, Pi.smul_apply, smul_eq_mul, fwB]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := fw_idx_zero h; rw [mul_one]
  · rw [mul_zero]

private lemma fw_dec_row (r : Fin 3 → ℂ) (hr : ∀ a, r a ≠ 0) (m : Fin 10) :
    ∑ a, ∑ b, ∑ c, r a * r b * r c * fwB m a b c ≠ 0 := by
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2
  fin_cases m <;> simp [Fin.sum_univ_three, fwB, flavourDecupletIdx] <;> ring_nf <;>
    simp [h0, h1, h2]

private lemma fwBar_B0 (U : FlavourMat) (i j k : Fin 3) :
    flavourBaryonAct U (fwB 0) i j k = U i 0 * U j 0 * U k 0 := by
  simp [flavourBaryonAct, fwB, flavourDecupletIdx, Fin.sum_univ_three]

private noncomputable def fwG : FlavourMat := fwW12 * fwW23
private noncomputable def fwG' : FlavourMat := fwW23 * fwW12

private lemma fwG_row (a : Fin 3) : fwG 0 a ≠ 0 := by
  fin_cases a <;> simp [fwG, fwW12, fwW23, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [Complex.ext_iff]

private lemma fwG'_col (a : Fin 3) : fwG' a 0 ≠ 0 := by
  fin_cases a <;> simp [fwG', fwW12, fwW23, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [Complex.ext_iff]

/-- **The baryon decuplet `10` (totally symmetric tensors, `U ⊗ U ⊗ U`) is irreducible.** -/
theorem flavourDecuplet_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourDecuplet := by
  refine ⟨fun h => ?_, fun W hWV hW => ?_⟩
  · have := finrank_flavourDecuplet
    rw [h, finrank_bot] at this
    exact absurd this (by norm_num)
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  have hW' : ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ x ∈ W, flavourBaryonAct U x ∈ W := hW
  obtain ⟨X, hX, hX0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hXd : X ∈ flavourDecuplet := hWV hX
  -- a basis tensor in `W`
  obtain ⟨m, hm⟩ : ∃ m, X (flavourDecupletRep1 m) (flavourDecupletRep2 m)
      (flavourDecupletRep3 m) ≠ 0 := by
    by_contra h
    push Not at h
    apply hX0
    have hXd' := hXd
    rw [← range_flavourDecupletEmb] at hXd'
    obtain ⟨c, rfl⟩ := hXd'
    have hc : c = 0 := by
      funext n
      have := h n
      change c (flavourDecupletIdx _ _ _) = 0 at this
      rwa [flavourDecupletIdx_rep] at this
    rw [hc, map_zero]
  have hBm : fwB m ∈ W := by
    have h := W.smul_mem (X (flavourDecupletRep1 m) (flavourDecupletRep2 m)
      (flavourDecupletRep3 m))⁻¹ (fwBarProj_mem hW' hX (fwRA m) (fwRB m))
    rw [fw_dec_proj hXd, smul_smul, inv_mul_cancel₀ hm, one_smul] at h
    exact h
  -- the highest-weight tensor `uuu`
  have hG : fwG ∈ specialUnitaryGroup (Fin 3) ℂ := Submonoid.mul_mem _ fwW12_mem fwW23_mem
  have hG' : fwG' ∈ specialUnitaryGroup (Fin 3) ℂ := Submonoid.mul_mem _ fwW23_mem fwW12_mem
  have hB0 : fwB 0 ∈ W := by
    have h1 := fwBarProj_mem hW' (hW' _ hG _ hBm) (fwRA 0) (fwRB 0)
    rw [fw_proj_zero] at h1
    have hne : flavourBaryonAct fwG (fwB m) 0 0 0 ≠ 0 := fw_dec_row (fun a => fwG 0 a) fwG_row m
    have h2 := W.smul_mem (flavourBaryonAct fwG (fwB m) 0 0 0)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  -- every basis tensor
  have hall : ∀ n, fwB n ∈ W := by
    intro n
    have hy : flavourBaryonAct fwG' (fwB 0) ∈ flavourDecuplet :=
      flavourDecuplet_invariant fwG' (fwB_mem 0)
    have h1 := fwBarProj_mem hW' (hW' _ hG' _ hB0) (fwRA n) (fwRB n)
    rw [fw_dec_proj hy, fwBar_B0] at h1
    have hne : fwG' (flavourDecupletRep1 n) 0 * fwG' (flavourDecupletRep2 n) 0 *
        fwG' (flavourDecupletRep3 n) 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (fwG'_col _) (fwG'_col _)) (fwG'_col _)
    have h2 := W.smul_mem (fwG' (flavourDecupletRep1 n) 0 * fwG' (flavourDecupletRep2 n) 0 *
        fwG' (flavourDecupletRep3 n) 0)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  refine le_antisymm hWV fun T hT => ?_
  rw [← range_flavourDecupletEmb] at hT
  obtain ⟨c, rfl⟩ := hT
  have hc : flavourDecupletEmb c = ∑ n, c n • fwB n := by
    funext i j k
    simp [flavourDecupletEmb, fwB, Finset.sum_apply]
  rw [hc]
  exact W.sum_mem fun n _ => W.smul_mem _ (hall n)

/-! ### The singlets -/

private lemma fw_irreducible_of_finrank_one {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (act : FlavourMat → X → X) (V : Submodule ℂ X)
    (hV : finrank ℂ V = 1) : FlavourIrreducible act V := by
  refine ⟨fun h => ?_, fun W hWV _ => ?_⟩
  · rw [h, finrank_bot] at hV; exact absurd hV (by norm_num)
  have hle : finrank ℂ W ≤ 1 := hV ▸ Submodule.finrank_mono hWV
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
  · exact Or.inl (Submodule.finrank_eq_zero.mp h)
  · exact Or.inr (Submodule.eq_of_le_of_finrank_eq hWV (h.trans hV.symm))

/-- **The meson singlet `1` is irreducible** (it is one-dimensional). -/
theorem flavourSinglet_irreducible : FlavourIrreducible flavourMesonAct flavourSinglet :=
  fw_irreducible_of_finrank_one _ _ finrank_flavourSinglet

/-- **The baryon singlet `1` (totally antisymmetric tensors) is irreducible** (it is
one-dimensional). -/
theorem flavourBaryonSinglet_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourBaryonSinglet :=
  fw_irreducible_of_finrank_one _ _ finrank_flavourBaryonSinglet

end Coelestis.ParticlePhysics
