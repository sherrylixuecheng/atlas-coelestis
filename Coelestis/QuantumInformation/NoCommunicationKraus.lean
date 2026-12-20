import QIT.Util.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# No-communication theorem for an arbitrary Kraus channel on B (QI-81 extension)

**Theory.** Alice holds system `A` and Bob holds system `B` of a joint state `ρ` on `A ⊗ B`.
Whatever trace-preserving completely positive operation Bob applies to his own system, the
reduced state of Alice, `Tr_B ρ`, does not change. Hence no local operation on `B` can send a
signal to `A`.

**Setting.** Finite index types `a` and `b`. Matrices are Lean-QIT's `QIT.CMatrix`, and the
partial trace over `B` is Lean-QIT's `QIT.partialTraceB`, the same object as in the parent
entry QI-81 (`QIT.partialTraceB_right_unitary_conj`). Bob's channel is given by a Kraus family
`K : ι → CMatrix b` over a finite index type `ι`; the operation on `A ⊗ B` is
`ρ ↦ Σ_j (1 ⊗ K_j) ρ (1 ⊗ K_j)†`.

**Assumptions.** The only hypothesis is trace preservation of Bob's channel, written as the
Kraus completeness relation `hTP : Σ_j K_j† K_j = 1`. No positivity, hermiticity or unit trace
of `ρ` is needed: the identity holds for every complex matrix `X` on `A × B`. Complete
positivity is automatic for a map in Kraus form and is not used.

**Version.** Finite-dimensional, Kraus-form version. The library used is Lean-QIT
(`vendor/Lean-QIT`), not physlib. The parent QI-81 is the special case of a single unitary Kraus
operator.

**Proof sketch.** For fixed `i, i'` the entry `(Tr_B X) i i'` is the trace of the `b × b` block
`X_{ii'} = (X (i, j) (i', j'))_{j j'}`, and the block of `(1 ⊗ K) X (1 ⊗ L)` is `K X_{ii'} L`.
Cyclicity of the ordinary trace gives `Tr_B ((1 ⊗ K) X (1 ⊗ L)) = Tr_B (X (1 ⊗ L K))`. With
`L = K_j†`, summing over `j` and using `Σ_j K_j† K_j = 1` leaves `Tr_B X`.

**Not covered.** Channels not given in Kraus form (the Choi/Kraus representation theorem is a
separate result, e.g. physlib `MatrixMap.IsCompletelyPositive.exists_kraus`, QI-05), selective
measurement outcomes on `B` (the statement is about the non-selective, outcome-averaged
operation), infinite-dimensional systems, and any relativistic causality statement.

Catalogue id: extension of QI-81. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped Kronecker

/-- The partial trace over `B` commutes with finite sums. -/
theorem partialTraceB_sum {a b ι : Type*} [Fintype b] [Fintype ι]
    (f : ι → CMatrix (a × b)) :
    partialTraceB (∑ j, f j) = ∑ j, partialTraceB (f j) := by
  ext i i'
  simp only [partialTraceB, Matrix.sum_apply, Finset.sum_apply]
  exact Finset.sum_comm

/-- An entry of the partial trace over `B` is the trace of the corresponding `b × b` block. -/
private lemma partialTraceB_apply_eq_trace {a b : Type*} [Fintype b]
    (X : CMatrix (a × b)) (i i' : a) :
    partialTraceB X i i' = Matrix.trace (Matrix.of fun j j' : b => X (i, j) (i', j')) :=
  rfl

/-- The `(i, i')` block of `(1 ⊗ K) Y` is `K` times the `(i, i')` block of `Y`. -/
private lemma block_kronecker_one_mul {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    (Y : CMatrix (a × b)) (K : CMatrix b) (i i' : a) :
    (Matrix.of fun j j' : b => (((1 : CMatrix a) ⊗ₖ K) * Y) (i, j) (i', j')) =
      K * Matrix.of fun j j' : b => Y (i, j) (i', j') := by
  ext j j'
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply]
  refine (Finset.sum_eq_single i ?_ ?_).trans ?_
  · intro p _ hp
    simp [Matrix.one_apply_ne' hp]
  · intro h
    exact absurd (Finset.mem_univ i) h
  · simp

/-- The `(i, i')` block of `Y (1 ⊗ L)` is the `(i, i')` block of `Y` times `L`. -/
private lemma block_mul_kronecker_one {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    (Y : CMatrix (a × b)) (L : CMatrix b) (i i' : a) :
    (Matrix.of fun j j' : b => (Y * ((1 : CMatrix a) ⊗ₖ L)) (i, j) (i', j')) =
      (Matrix.of fun j j' : b => Y (i, j) (i', j')) * L := by
  ext j j'
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply]
  refine (Finset.sum_eq_single i' ?_ ?_).trans ?_
  · intro p _ hp
    simp [Matrix.one_apply_ne hp]
  · intro h
    exact absurd (Finset.mem_univ i') h
  · simp

/-- Cyclicity of the partial trace on the traced-out factor:
`Tr_B ((1 ⊗ K) X (1 ⊗ L)) = Tr_B (X (1 ⊗ L K))`. -/
theorem partialTraceB_kronecker_one_mul_mul {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] (X : CMatrix (a × b)) (K L : CMatrix b) :
    partialTraceB (((1 : CMatrix a) ⊗ₖ K) * X * ((1 : CMatrix a) ⊗ₖ L)) =
      partialTraceB (X * ((1 : CMatrix a) ⊗ₖ (L * K))) := by
  ext i i'
  rw [partialTraceB_apply_eq_trace, partialTraceB_apply_eq_trace]
  simp only [block_mul_kronecker_one, block_kronecker_one_mul]
  exact (Matrix.trace_mul_cycle _ _ _).trans (Matrix.trace_mul_comm _ _)

/-- **No-communication theorem (Kraus form).** If Bob's operation on `B` has Kraus operators
`K_j` with `Σ_j K_j† K_j = 1`, then for every matrix `X` on `A × B`,
`Tr_B Σ_j (1 ⊗ K_j) X (1 ⊗ K_j)† = Tr_B X`. -/
theorem partialTraceB_kraus_eq {a b ι : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype ι] (X : CMatrix (a × b)) (K : ι → CMatrix b)
    (hTP : ∑ j, star (K j) * K j = 1) :
    partialTraceB (∑ j, ((1 : CMatrix a) ⊗ₖ K j) * X * star ((1 : CMatrix a) ⊗ₖ K j)) =
      partialTraceB X := by
  have hstar : ∀ j, star ((1 : CMatrix a) ⊗ₖ K j) = (1 : CMatrix a) ⊗ₖ star (K j) := by
    intro j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]
  have hsum : (∑ j, (1 : CMatrix a) ⊗ₖ (star (K j) * K j)) =
      (1 : CMatrix a) ⊗ₖ ∑ j, star (K j) * K j := by
    ext ⟨p, q⟩ ⟨r, s⟩
    simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  calc partialTraceB (∑ j, ((1 : CMatrix a) ⊗ₖ K j) * X * star ((1 : CMatrix a) ⊗ₖ K j))
      = ∑ j, partialTraceB (((1 : CMatrix a) ⊗ₖ K j) * X *
          star ((1 : CMatrix a) ⊗ₖ K j)) := partialTraceB_sum _
    _ = ∑ j, partialTraceB (X * ((1 : CMatrix a) ⊗ₖ (star (K j) * K j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hstar j, partialTraceB_kronecker_one_mul_mul]
    _ = partialTraceB (∑ j, X * ((1 : CMatrix a) ⊗ₖ (star (K j) * K j))) :=
        (partialTraceB_sum _).symm
    _ = partialTraceB (X * ((1 : CMatrix a) ⊗ₖ ∑ j, star (K j) * K j)) := by
        rw [← Matrix.mul_sum, hsum]
    _ = partialTraceB X := by
        rw [hTP, one_kronecker_one, Matrix.mul_one]

end Coelestis.QuantumInformation
