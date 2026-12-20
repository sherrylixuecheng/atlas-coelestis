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

Catalogue id: extension of QI-81.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped Kronecker

/-- The partial trace over `B` commutes with finite sums. -/
theorem partialTraceB_sum {a b ι : Type*} [Fintype b] [Fintype ι]
    (f : ι → CMatrix (a × b)) :
    partialTraceB (∑ j, f j) = ∑ j, partialTraceB (f j) := by
  sorry

/-- Cyclicity of the partial trace on the traced-out factor:
`Tr_B ((1 ⊗ K) X (1 ⊗ L)) = Tr_B (X (1 ⊗ L K))`. -/
theorem partialTraceB_kronecker_one_mul_mul {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] (X : CMatrix (a × b)) (K L : CMatrix b) :
    partialTraceB (((1 : CMatrix a) ⊗ₖ K) * X * ((1 : CMatrix a) ⊗ₖ L)) =
      partialTraceB (X * ((1 : CMatrix a) ⊗ₖ (L * K))) := by
  sorry

/-- **No-communication theorem (Kraus form).** If Bob's operation on `B` has Kraus operators
`K_j` with `Σ_j K_j† K_j = 1`, then for every matrix `X` on `A × B`,
`Tr_B Σ_j (1 ⊗ K_j) X (1 ⊗ K_j)† = Tr_B X`. -/
theorem partialTraceB_kraus_eq {a b ι : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype ι] (X : CMatrix (a × b)) (K : ι → CMatrix b)
    (hTP : ∑ j, star (K j) * K j = 1) :
    partialTraceB (∑ j, ((1 : CMatrix a) ⊗ₖ K j) * X * star ((1 : CMatrix a) ⊗ₖ K j)) =
      partialTraceB X := by
  sorry

end Coelestis.QuantumInformation
