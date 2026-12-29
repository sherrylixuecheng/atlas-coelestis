import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic

/-!
# PP-03 · Eightfold way: SU(3) flavour multiplets (statement)

**Theory.** In the eightfold way (Gell-Mann; Ne'eman, 1961) hadrons are grouped into multiplets
of an approximate flavour symmetry `SU(3)` acting on the three light quarks `u, d, s` (the
fundamental `3`). Mesons are quark–antiquark states `3 ⊗ 3̄ = 8 ⊕ 1`; baryons are three-quark
states `3 ⊗ 3 ⊗ 3 = 10 ⊕ 8 ⊕ 8 ⊕ 1`, built on the two-quark step `3 ⊗ 3 = 6 ⊕ 3̄`. This file
states those decompositions as decompositions of the tensor spaces into complementary
`SU(3)`-invariant subspaces of the stated dimensions.

**Setting.** Finite-dimensional linear algebra over `ℂ`, with Mathlib's
`Matrix.specialUnitaryGroup (Fin 3) ℂ` as `SU(3)`.
* `3 ⊗ 3̄` is the space of `3 × 3` complex matrices `A` (`A_{ij}` the amplitude of `q_i q̄^j`), with
  `U` acting by `A ↦ U A U†`. The octet is the traceless matrices, the singlet the multiples of
  the identity. Invariance is stated for `U ∈ SU(3)`.
* `3 ⊗ 3` is the same matrix space with `A ↦ U A Uᵀ`. The sextet is the symmetric matrices, the
  antitriplet the antisymmetric ones. Invariance holds for every `3 × 3` matrix `U` and is stated
  that way. That the antisymmetric part *is* a `3̄` is stated through the ε-map
  `v ↦ (ε_{ijk} v_k)_{ij}`: it is a linear isomorphism of `ℂ³` onto the antisymmetric matrices, and
  for `U ∈ SU(3)` it intertwines `v ↦ Ū v` (complex-conjugate matrix, the `3̄` action) with
  `A ↦ U A Uᵀ`. The proof needs `det U = 1`.
* `3 ⊗ 3 ⊗ 3` is the space of tensors `T_{ijk}` (`Fin 3 → Fin 3 → Fin 3 → ℂ`) with
  `(U·T)_{ijk} = Σ U_{ia} U_{jb} U_{kc} T_{abc}`. The decuplet is the totally symmetric tensors, the
  singlet the totally antisymmetric ones, and the mixed-symmetry part the tensors killed by both
  the symmetrizer and the antisymmetrizer. The mixed part is split into the two standard mixed
  octets: tensors in it symmetric (`M_S`), respectively antisymmetric (`M_A`), in the first two
  indices. All these subspaces are invariant for every `U`.

**Covered.** Invariance of every piece; `3 ⊗ 3̄ = 8 ⊕ 1` and `3 ⊗ 3 = 6 ⊕ 3̄` as `IsCompl`
statements with dimensions `8, 1, 6, 3`; the `3̄` transformation law of the antisymmetric part;
`3 ⊗ 3 ⊗ 3 = (10 ⊕ 1) ⊕ mixed` (`Disjoint` and `IsCompl`) with dimensions `10, 1, 16`, and
`mixed = M_S ⊕ M_A` with dimensions `8, 8`. Irreducibility (`FlavourIrreducible`: non-zero, and
every `SU(3)`-invariant subspace is `0` or everything) of `8`, `1`, `6`, `3̄`, `10`, `M_S`, `M_A`
and the baryon `1`, and of the quark triplet `3`. The meson octet with `A ↦ U A U†` is the (complexified) adjoint
representation; it is isomorphic to `M_A` through `Φ(A)_{abk} = Σ_j ε_{abj} A_{kj}`, and `M_A` is
isomorphic to `M_S` through `Ψ(T)_{abk} = T_{kba} + T_{kab}`: both are linear bijections between
the subspaces that commute with the actions (`Φ` for `U ∈ SU(3)`, `Ψ` for every `U`).

**Not covered here.** Particle assignments (which hadron sits where), hypercharge and isospin
weights, the Gell-Mann matrices and the Lie algebra `su(3)`, symmetry breaking and mass formulas
(PP-04), and colour (PP-07). The physlib file
`PhyslibAlpha/Particles/StandardModel/GaugeGroup/AdjointMatrix.lean` defines the `8 × 8` adjoint
matrix of `SU(3)` in the Gell-Mann basis but no decomposition of tensor products, so nothing is
imported.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ParticlePhysics/EightfoldWay.lean` under the same names.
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

/-- Proof auxiliary · PP-03.17. -/
theorem flavour_star_mul_self {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ) :
    star U * U = 1 := by
  sorry

/-- Proof auxiliary · PP-03.18. -/
theorem flavour_mul_star_self {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ) :
    U * star U = 1 := by
  sorry

/-- **`3 ⊗ 3̄`: the octet is invariant under `A ↦ U A U†` for `U ∈ SU(3)`.** -/
theorem flavourOctet_invariant {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ)
    {A : FlavourMat} (hA : A ∈ flavourOctet) : flavourMesonAct U A ∈ flavourOctet := by
  sorry

/-- **`3 ⊗ 3̄`: the singlet is invariant under `A ↦ U A U†` for `U ∈ SU(3)`.** -/
theorem flavourSinglet_invariant {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ)
    {A : FlavourMat} (hA : A ∈ flavourSinglet) : flavourMesonAct U A ∈ flavourSinglet := by
  sorry

/-- **`3 ⊗ 3̄ = 8 ⊕ 1`.** -/
theorem isCompl_flavourOctet_flavourSinglet : IsCompl flavourOctet flavourSinglet := by
  sorry

/-- **The singlet of `3 ⊗ 3̄` has dimension 1.** -/
theorem finrank_flavourSinglet : finrank ℂ flavourSinglet = 1 := by
  sorry

/-- **The octet of `3 ⊗ 3̄` has dimension 8.** -/
theorem finrank_flavourOctet : finrank ℂ flavourOctet = 8 := by
  sorry

/-- **`3 ⊗ 3`: the sextet is invariant under `A ↦ U A Uᵀ` (for every `3 × 3` matrix `U`).** -/
theorem flavourSextet_invariant (U : FlavourMat) {A : FlavourMat} (hA : A ∈ flavourSextet) :
    flavourDiquarkAct U A ∈ flavourSextet := by
  sorry

/-- **`3 ⊗ 3`: the antitriplet is invariant under `A ↦ U A Uᵀ` (for every `U`).** -/
theorem flavourAntitriplet_invariant (U : FlavourMat) {A : FlavourMat}
    (hA : A ∈ flavourAntitriplet) :
    flavourDiquarkAct U A ∈ flavourAntitriplet := by
  sorry

/-- **`3 ⊗ 3 = 6 ⊕ 3̄`.** -/
theorem isCompl_flavourSextet_flavourAntitriplet : IsCompl flavourSextet flavourAntitriplet := by
  sorry

/-- Proof auxiliary · PP-03.19. -/
theorem flavourEpsMat_mem_flavourAntitriplet (v : Fin 3 → ℂ) :
    flavourEpsMat v ∈ flavourAntitriplet := by
  sorry

/-- The ε-map `v ↦ ε_{ijk} v_k` is injective. -/
theorem flavourEpsMat_injective : Function.Injective flavourEpsMat := by
  sorry

/-- Proof auxiliary · PP-03.20. -/
theorem exists_flavourEpsMat_of_mem_flavourAntitriplet {A : FlavourMat}
    (hA : A ∈ flavourAntitriplet) :
    ∃ v, A = flavourEpsMat v := by
  sorry

/-- The image of the ε-map is exactly the antisymmetric matrices (so `3̄ ≅ ℂ³` linearly). -/
theorem range_flavourEpsMatLin : LinearMap.range flavourEpsMatLin = flavourAntitriplet := by
  sorry

/-- **The antisymmetric part of `3 ⊗ 3` has dimension 3.** -/
theorem finrank_flavourAntitriplet : finrank ℂ flavourAntitriplet = 3 := by
  sorry

/-- **The symmetric part of `3 ⊗ 3` has dimension 6.** -/
theorem finrank_flavourSextet : finrank ℂ flavourSextet = 6 := by
  sorry

/-- Formalization result · PP-03.21. -/
theorem mul_flavourEpsMat_mul_transpose (M : FlavourMat) (v : Fin 3 → ℂ) :
    M * flavourEpsMat v * Mᵀ = flavourEpsMat ((adjugate M)ᵀ *ᵥ v) := by
  sorry

/-- **The antisymmetric part of `3 ⊗ 3` transforms as `3̄`.** -/
theorem flavourDiquarkAct_flavourEpsMat {U : FlavourMat} (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ)
    (v : Fin 3 → ℂ) :
    flavourDiquarkAct U (flavourEpsMat v) = flavourEpsMat (U.map star *ᵥ v) := by
  sorry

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

/-- Formalization result · PP-03.22. -/
theorem flavourBaryonAct_flavourSwap12 (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourSwap12 = flavourSwap12 ∘ₗ flavourBaryonAct U := by
  sorry

/-- Formalization result · PP-03.23. -/
theorem flavourBaryonAct_flavourSwap23 (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourSwap23 = flavourSwap23 ∘ₗ flavourBaryonAct U := by
  sorry

/-- Formalization result · PP-03.24. -/
theorem flavourBaryonAct_flavourSymmetrizer (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourSymmetrizer = flavourSymmetrizer ∘ₗ flavourBaryonAct U := by
  sorry

/-- Formalization result · PP-03.25. -/
theorem flavourBaryonAct_flavourAntisymmetrizer (U : FlavourMat) :
    flavourBaryonAct U ∘ₗ flavourAntisymmetrizer =
      flavourAntisymmetrizer ∘ₗ flavourBaryonAct U := by
  sorry

/-- **`3 ⊗ 3 ⊗ 3`: the decuplet is invariant under `U ⊗ U ⊗ U` (for every `U`).** -/
theorem flavourDecuplet_invariant (U : FlavourMat) {T : FlavourTensor3}
    (hT : T ∈ flavourDecuplet) :
    flavourBaryonAct U T ∈ flavourDecuplet := by
  sorry

/-- **`3 ⊗ 3 ⊗ 3`: the totally antisymmetric singlet is invariant under `U ⊗ U ⊗ U`.** -/
theorem flavourBaryonSinglet_invariant (U : FlavourMat) {T : FlavourTensor3}
    (hT : T ∈ flavourBaryonSinglet) :
    flavourBaryonAct U T ∈ flavourBaryonSinglet := by
  sorry

/-- **`3 ⊗ 3 ⊗ 3`: the mixed-symmetry part is invariant under `U ⊗ U ⊗ U`.** -/
theorem flavourMixed_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourMixed) :
    flavourBaryonAct U T ∈ flavourMixed := by
  sorry

/-- Proof auxiliary · PP-03.26. -/
theorem flavourDecuplet_perms {T : FlavourTensor3} (hT : T ∈ flavourDecuplet) (i j k : Fin 3) :
    T j i k = T i j k ∧ T i k j = T i j k ∧ T k j i = T i j k ∧ T j k i = T i j k ∧
      T k i j = T i j k := by
  sorry

/-- Proof auxiliary · PP-03.27. -/
theorem flavourBaryonSinglet_perms {T : FlavourTensor3} (hT : T ∈ flavourBaryonSinglet)
    (i j k : Fin 3) :
    T j i k = -T i j k ∧ T i k j = -T i j k ∧ T k j i = -T i j k ∧ T j k i = T i j k ∧
      T k i j = T i j k := by
  sorry

lemma flavourSymmetrizer_apply (T : FlavourTensor3) (i j k : Fin 3) :
    flavourSymmetrizer T i j k =
      (1 / 6 : ℂ) * (T i j k + T j i k + T i k j + T k j i + T j k i + T k i j) := by
  sorry

lemma flavourAntisymmetrizer_apply (T : FlavourTensor3) (i j k : Fin 3) :
    flavourAntisymmetrizer T i j k =
      (1 / 6 : ℂ) * (T i j k - T j i k - T i k j - T k j i + T j k i + T k i j) := by
  sorry

/-- Formalization result · PP-03.28. -/
theorem flavourSymmetrizer_mem (T : FlavourTensor3) : flavourSymmetrizer T ∈ flavourDecuplet := by
  sorry

/-- Formalization result · PP-03.29. -/
theorem flavourAntisymmetrizer_mem (T : FlavourTensor3) :
    flavourAntisymmetrizer T ∈ flavourBaryonSinglet := by
  sorry

/-- Formalization result · PP-03.30. -/
theorem flavourSymmetrizer_of_mem_decuplet {T : FlavourTensor3} (hT : T ∈ flavourDecuplet) :
    flavourSymmetrizer T = T := by
  sorry

/-- Formalization result · PP-03.31. -/
theorem flavourAntisymmetrizer_of_mem_decuplet {T : FlavourTensor3} (hT : T ∈ flavourDecuplet) :
    flavourAntisymmetrizer T = 0 := by
  sorry

/-- Formalization result · PP-03.32. -/
theorem flavourSymmetrizer_of_mem_singlet {T : FlavourTensor3} (hT : T ∈ flavourBaryonSinglet) :
    flavourSymmetrizer T = 0 := by
  sorry

/-- Formalization result · PP-03.33. -/
theorem flavourAntisymmetrizer_of_mem_singlet {T : FlavourTensor3}
    (hT : T ∈ flavourBaryonSinglet) : flavourAntisymmetrizer T = T := by
  sorry

/-- The decuplet and the totally antisymmetric singlet meet only in `0`. -/
theorem disjoint_flavourDecuplet_flavourBaryonSinglet :
    Disjoint flavourDecuplet flavourBaryonSinglet := by
  sorry

/-- **`3 ⊗ 3 ⊗ 3 = 10 ⊕ 1 ⊕ (mixed)`.** -/
theorem isCompl_flavourMixed :
    IsCompl (flavourDecuplet ⊔ flavourBaryonSinglet) flavourMixed := by
  sorry

def flavourDecupletIdx : Fin 3 → Fin 3 → Fin 3 → Fin 10 :=
  ![![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]], ![![1, 3, 4], ![3, 6, 7], ![4, 7, 8]],
    ![![2, 4, 5], ![4, 7, 8], ![5, 8, 9]]]

def flavourDecupletRep1 : Fin 10 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 2]

def flavourDecupletRep2 : Fin 10 → Fin 3 := ![0, 0, 0, 1, 1, 2, 1, 1, 2, 2]

def flavourDecupletRep3 : Fin 10 → Fin 3 := ![0, 1, 2, 1, 2, 2, 1, 2, 2, 2]

def flavourDecupletEmb : (Fin 10 → ℂ) →ₗ[ℂ] FlavourTensor3 where
  toFun c i j k := c (flavourDecupletIdx i j k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Proof auxiliary · PP-03.34. -/
theorem flavourDecupletIdx_rep (n : Fin 10) :
    flavourDecupletIdx (flavourDecupletRep1 n) (flavourDecupletRep2 n) (flavourDecupletRep3 n) =
      n := by
  sorry

/-- Proof auxiliary · PP-03.35. -/
theorem flavourDecupletEmb_injective : Function.Injective flavourDecupletEmb := by
  sorry

/-- Formalization result · PP-03.36. -/
theorem range_flavourDecupletEmb : LinearMap.range flavourDecupletEmb = flavourDecuplet := by
  sorry

/-- **The decuplet has dimension 10.** -/
theorem finrank_flavourDecuplet : finrank ℂ flavourDecuplet = 10 := by
  sorry

noncomputable def flavourBaryonSingletGen : FlavourTensor3 :=
  flavourAntisymmetrizer fun i j k => if i = 0 ∧ j = 1 ∧ k = 2 then 6 else 0

/-- Formalization result · PP-03.37. -/
theorem flavourBaryonSinglet_eq_span :
    flavourBaryonSinglet = Submodule.span ℂ {flavourBaryonSingletGen} := by
  sorry

/-- Proof auxiliary · PP-03.38. -/
theorem flavourBaryonSingletGen_ne_zero : flavourBaryonSingletGen ≠ 0 := by
  sorry

/-- **The totally antisymmetric part of `3 ⊗ 3 ⊗ 3` has dimension 1.** -/
theorem finrank_flavourBaryonSinglet : finrank ℂ flavourBaryonSinglet = 1 := by
  sorry

/-- Proof auxiliary · PP-03.39. -/
theorem finrank_flavourTensor3 : finrank ℂ FlavourTensor3 = 27 := by
  sorry

/-- **The mixed-symmetry part of `3 ⊗ 3 ⊗ 3` has dimension 16.** -/
theorem finrank_flavourMixed : finrank ℂ flavourMixed = 16 := by
  sorry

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

/-- Formalization result · PP-03.40. -/
theorem flavourSym12_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourSym12) :
    flavourBaryonAct U T ∈ flavourSym12 := by
  sorry

/-- Formalization result · PP-03.41. -/
theorem flavourAnti12_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourAnti12) :
    flavourBaryonAct U T ∈ flavourAnti12 := by
  sorry

/-- **`3 ⊗ 3 ⊗ 3`: the mixed octet symmetric in the first pair is invariant.** -/
theorem flavourMixedS_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourMixedS) :
    flavourBaryonAct U T ∈ flavourMixedS := by
  sorry

/-- **`3 ⊗ 3 ⊗ 3`: the mixed octet antisymmetric in the first pair is invariant.** -/
theorem flavourMixedA_invariant (U : FlavourMat) {T : FlavourTensor3} (hT : T ∈ flavourMixedA) :
    flavourBaryonAct U T ∈ flavourMixedA := by
  sorry

/-- Formalization result · PP-03.42. -/
theorem flavourAntisymmetrizer_of_mem_sym12 {T : FlavourTensor3} (hT : T ∈ flavourSym12) :
    flavourAntisymmetrizer T = 0 := by
  sorry

/-- Formalization result · PP-03.43. -/
theorem flavourSymmetrizer_of_mem_anti12 {T : FlavourTensor3} (hT : T ∈ flavourAnti12) :
    flavourSymmetrizer T = 0 := by
  sorry

/-- Proof auxiliary. -/
theorem flavourDecuplet_le_sym12 : flavourDecuplet ≤ flavourSym12 := by
  sorry

/-- Proof auxiliary. -/
theorem flavourBaryonSinglet_le_anti12 : flavourBaryonSinglet ≤ flavourAnti12 := by
  sorry

/-- Formalization result · PP-03.44. -/
theorem flavourDecuplet_sup_mixedS : flavourDecuplet ⊔ flavourMixedS = flavourSym12 := by
  sorry

/-- Formalization result · PP-03.45. -/
theorem disjoint_flavourDecuplet_mixedS : Disjoint flavourDecuplet flavourMixedS := by
  sorry

/-- Formalization result · PP-03.46. -/
theorem flavourBaryonSinglet_sup_mixedA :
    flavourBaryonSinglet ⊔ flavourMixedA = flavourAnti12 := by
  sorry

/-- Formalization result · PP-03.47. -/
theorem disjoint_flavourBaryonSinglet_mixedA : Disjoint flavourBaryonSinglet flavourMixedA := by
  sorry

/-- Formalization result · PP-03.48. -/
theorem isCompl_flavourSym12_anti12 : IsCompl flavourSym12 flavourAnti12 := by
  sorry

def flavourPairIdx : Fin 3 → Fin 3 → Fin 6 := ![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]]

def flavourSym12Emb : (Fin 6 → Fin 3 → ℂ) →ₗ[ℂ] FlavourTensor3 where
  toFun c i j k := c (flavourPairIdx i j) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Proof auxiliary · PP-03.49. -/
theorem flavourSym12Emb_injective : Function.Injective flavourSym12Emb := by
  sorry

/-- Formalization result · PP-03.50. -/
theorem range_flavourSym12Emb : LinearMap.range flavourSym12Emb = flavourSym12 := by
  sorry

/-- Formalization result · PP-03.51. -/
theorem finrank_flavourSym12 : finrank ℂ flavourSym12 = 18 := by
  sorry

/-- Formalization result · PP-03.52. -/
theorem finrank_flavourAnti12 : finrank ℂ flavourAnti12 = 9 := by
  sorry

/-- **The symmetric-in-first-pair mixed octet has dimension 8.** -/
theorem finrank_flavourMixedS : finrank ℂ flavourMixedS = 8 := by
  sorry

/-- **The antisymmetric-in-first-pair mixed octet has dimension 8.** -/
theorem finrank_flavourMixedA : finrank ℂ flavourMixedA = 8 := by
  sorry

/-- **The mixed part is the direct sum of the two octets: `16 = 8 ⊕ 8`.** -/
theorem flavourMixedS_sup_mixedA : flavourMixedS ⊔ flavourMixedA = flavourMixed := by
  sorry

/-- The two mixed octets meet only in `0`. -/
theorem disjoint_flavourMixedS_mixedA : Disjoint flavourMixedS flavourMixedA := by
  sorry

end Coelestis.ParticlePhysics

-- ==== appended: R-PP03 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace Coelestis.ParticlePhysics

open Matrix Module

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

/-- **The quark triplet `3` (`v ↦ U v` on `ℂ³`) is irreducible.** -/
theorem flavourTriplet_irreducible :
    FlavourIrreducible (fun U v => U *ᵥ v) (⊤ : Submodule ℂ (Fin 3 → ℂ)) := by
  sorry

/-- **The antitriplet `3̄` (antisymmetric `3 ⊗ 3`, `A ↦ U A Uᵀ`) is irreducible.** -/
theorem flavourAntitriplet_irreducible :
    FlavourIrreducible flavourDiquarkAct flavourAntitriplet := by
  sorry

/-- **The meson octet `8` (traceless matrices, `A ↦ U A U†`, the complexified adjoint
representation of `SU(3)`) is irreducible.** -/
theorem flavourOctet_irreducible : FlavourIrreducible flavourMesonAct flavourOctet := by
  sorry

/-- **The adjoint-to-`M_A` map is `SU(3)`-equivariant** (it needs `det U = 1`). -/
theorem flavourOctetToMixedA_equivariant {U : FlavourMat}
    (hU : U ∈ specialUnitaryGroup (Fin 3) ℂ) (A : FlavourMat) :
    flavourOctetToMixedA (flavourMesonAct U A) =
      flavourBaryonAct U (flavourOctetToMixedA A) := by
  sorry

/-- **The adjoint representation and `M_A` are isomorphic**: `Φ` maps the octet bijectively onto
`M_A` (equivariance: `flavourOctetToMixedA_equivariant`). -/
theorem bijOn_flavourOctetToMixedA :
    Set.BijOn flavourOctetToMixedA (flavourOctet : Set FlavourMat)
      (flavourMixedA : Set FlavourTensor3) := by
  sorry

/-- **The `M_A`-to-`M_S` map commutes with `U ⊗ U ⊗ U` for every `U`.** -/
theorem flavourMixedAToMixedS_equivariant (U : FlavourMat) (T : FlavourTensor3) :
    flavourMixedAToMixedS (flavourBaryonAct U T) =
      flavourBaryonAct U (flavourMixedAToMixedS T) := by
  sorry

/-- **`M_A` and `M_S` are isomorphic**: `Ψ` maps `M_A` bijectively onto `M_S` (equivariance:
`flavourMixedAToMixedS_equivariant`). -/
theorem bijOn_flavourMixedAToMixedS :
    Set.BijOn flavourMixedAToMixedS (flavourMixedA : Set FlavourTensor3)
      (flavourMixedS : Set FlavourTensor3) := by
  sorry

/-- **The adjoint representation and `M_S` are isomorphic**: `Ψ ∘ Φ` is an equivariant bijection
of the octet onto `M_S`. -/
theorem flavourOctet_iso_mixedS :
    Set.BijOn (flavourMixedAToMixedS ∘ₗ flavourOctetToMixedA) (flavourOctet : Set FlavourMat)
        (flavourMixedS : Set FlavourTensor3) ∧
      ∀ U ∈ specialUnitaryGroup (Fin 3) ℂ, ∀ A : FlavourMat,
        (flavourMixedAToMixedS ∘ₗ flavourOctetToMixedA) (flavourMesonAct U A) =
          flavourBaryonAct U ((flavourMixedAToMixedS ∘ₗ flavourOctetToMixedA) A) := by
  sorry

/-- **The mixed octet `M_A` is irreducible.** -/
theorem flavourMixedA_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourMixedA := by
  sorry

/-- **The mixed octet `M_S` is irreducible.** -/
theorem flavourMixedS_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourMixedS := by
  sorry

/-- **The diquark sextet `6` (symmetric matrices, `A ↦ U A Uᵀ`) is irreducible.** -/
theorem flavourSextet_irreducible : FlavourIrreducible flavourDiquarkAct flavourSextet := by
  sorry

/-- **The baryon decuplet `10` (totally symmetric tensors, `U ⊗ U ⊗ U`) is irreducible.** -/
theorem flavourDecuplet_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourDecuplet := by
  sorry

/-- **The meson singlet `1` is irreducible** (it is one-dimensional). -/
theorem flavourSinglet_irreducible : FlavourIrreducible flavourMesonAct flavourSinglet := by
  sorry

/-- **The baryon singlet `1` (totally antisymmetric tensors) is irreducible** (it is
one-dimensional). -/
theorem flavourBaryonSinglet_irreducible :
    FlavourIrreducible (fun U T => flavourBaryonAct U T) flavourBaryonSinglet := by
  sorry

end Coelestis.ParticlePhysics
