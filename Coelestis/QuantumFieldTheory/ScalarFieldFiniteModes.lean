import BosonicLean.Fock.Ladder
import Mathlib.Algebra.Lie.Basic

/-!
# QF-65 · Commutator of a scalar field with finitely many modes

On the formal bosonic Fock space, a finite-mode field is a sum of annihilation
operators with complex weights and creation operators with the conjugate weights.
The mode CCR reduce its commutator to a scalar multiple of the identity.
The mode cutoff alone supplies no support statement in spacetime.
-/

namespace Coelestis.QuantumFieldTheory

open BosonicLean.Fock
open scoped BigOperators ComplexConjugate

attribute [local instance] LieRing.ofAssociativeRing

/-- The formal scalar field with annihilation coefficients `z` and conjugate
creation coefficients, summed over a finite list of mode labels. -/
noncomputable def scalarFieldModes {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    Module.End ℂ (FormalFock ι ℂ) :=
  ∑ i ∈ s, (z i • FormalFock.annihilate i + (conj (z i)) • FormalFock.create i)

/-- The field commutator is the signed pairing of the two profiles times the identity. -/
theorem scalarFieldModes_commutator {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z w : ι → ℂ) :
    ⁅scalarFieldModes s z, scalarFieldModes s w⁆ =
      (∑ i ∈ s, (z i * conj (w i) - conj (z i) * w i)) • 1 := by
  rw [scalarFieldModes, scalarFieldModes, sum_lie_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [add_lie, lie_add, smul_lie, lie_smul, FormalFock.lie_annihilate_create,
      show ⁅(FormalFock.create i : Module.End ℂ (FormalFock ι ℂ)),
        FormalFock.annihilate i⁆ = -1 by
          rw [← lie_skew, FormalFock.lie_annihilate_create, ite_eq_left rfl],
      smul_smul, sub_eq_add_neg]
    rw [← neg_smul, ← add_smul]
    congr 1
    ring
  · intro j _ hji
    simp [add_lie, lie_add, smul_lie, lie_smul, FormalFock.lie_annihilate_create,
      FormalFock.lie_create_create, FormalFock.lie_annihilate_annihilate, Ne.symm hji,
      show ⁅(FormalFock.create i : Module.End ℂ (FormalFock ι ℂ)),
        FormalFock.annihilate j⁆ = 0 by
          rw [← lie_skew, FormalFock.lie_annihilate_create, ite_eq_right hji, neg_zero]]

end Coelestis.QuantumFieldTheory
