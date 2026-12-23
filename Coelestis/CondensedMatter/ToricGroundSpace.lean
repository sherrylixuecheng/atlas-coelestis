import QEC.Stabilizer.Codes.Toric.StabilizerCode
import QEC.Stabilizer.Framework.Core.Stabilizer.CodespaceDimension

/-!
# Square-torus stabilizer ground space (CD-25)

Reuse QECLean’s edge-indexed toric code at lattice side L ≥ 2. The positive
quadratic penalty is a sum of squared Pauli-check residuals over all vertices
and faces. Its zero modes are exactly the common +1 eigenspace. QECLean's
two-logical-qubit theorem then gives the four-dimensional zero-energy space.
A change in the normalization of each positive penalty leaves this space intact.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Quantum Quantum.StabilizerGroup Quantum.StabilizerGroup.ToricCodeN
open scoped BigOperators Matrix

/-- Squared Euclidean residual of a Pauli check. -/
noncomputable def toricCheckPenalty {n : ℕ} (g : NQubitPauliGroupElement n)
    (v : NQubitVec n) : ℝ :=
  ∑ b, ‖(g.toMatrix *ᵥ v - v) b‖ ^ 2

/-- Sum of squared check residuals for the positive stabilizer Hamiltonian. -/
noncomputable def toricCheckEnergy (L : ℕ) [Fact (2 ≤ L)] (v : NQubitVec (numQubits L)) : ℝ :=
  ∑ p : Fin L × Fin L,
    (toricCheckPenalty (vertexStab L p.1 p.2) v + toricCheckPenalty (faceStab L p.1 p.2) v)

/-- The toric Pauli matrices associated to all vertices and faces commute. -/
theorem toric_checks_matrix_commute (L : ℕ) [Fact (2 ≤ L)]
    {g h : NQubitPauliGroupElement (numQubits L)} (hg : g ∈ generators L)
    (hh : h ∈ generators L) : Commute g.toMatrix h.toMatrix := by
  show g.toMatrix * h.toMatrix = h.toMatrix * g.toMatrix
  simpa only [NQubitPauliGroupElement.toMatrix_mul] using
    congrArg NQubitPauliGroupElement.toMatrix (generators_commute L g hg h hh)

/-- The positive toric check energy is zero exactly on the common +1
codespace, which has complex dimension four. -/
theorem toric_zero_energy_codespace (L : ℕ) [Fact (2 ≤ L)] :
    (∀ v : NQubitVec (numQubits L), 0 ≤ toricCheckEnergy L v ∧
      (toricCheckEnergy L v = 0 ↔ v ∈ codespaceSubmodule (ToricCodeN.stabilizerGroup L))) ∧
    Module.finrank ℂ (codespaceSubmodule (ToricCodeN.stabilizerGroup L)) = 4 := by
  have hp {n : ℕ} (g : NQubitPauliGroupElement n) (v : NQubitVec n) :
      0 ≤ toricCheckPenalty g v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hzero {n : ℕ} (g : NQubitPauliGroupElement n) (v : NQubitVec n) :
      toricCheckPenalty g v = 0 ↔ IsStabilizedVec g v := by
    unfold toricCheckPenalty IsStabilizedVec
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [Finset.mem_univ, true_implies, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),
      norm_eq_zero, Pi.sub_apply, sub_eq_zero]
    exact ⟨funext, congrFun⟩
  refine ⟨?_, ?_⟩
  · intro v
    unfold toricCheckEnergy
    refine ⟨Finset.sum_nonneg (fun p _ => add_nonneg (hp _ _) (hp _ _)), ?_⟩
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => add_nonneg (hp _ _) (hp _ _))]
    simp only [Finset.mem_univ, true_implies]
    change (∀ p : Fin L × Fin L, _) ↔
      ∀ g ∈ (ToricCodeN.stabilizerGroup L).toSubgroup, IsStabilizedVec g v
    rw [stabilizerGroup_toSubgroup_eq, subgroup]
    constructor
    · intro checks g hg
      refine Subgroup.closure_induction (p := fun k _ => IsStabilizedVec k v)
        ?_ (identity_stabilizes_vec v) (fun _ _ _ _ h₁ h₂ => h₁.mul h₂)
        (fun _ _ h => h.inv) hg
      intro k hk
      rcases hk with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · apply (hzero _ _).mp
        change toricCheckPenalty (vertexStab L p.1 p.2) v = 0
        linarith [checks p, hp (vertexStab L p.1 p.2) v, hp (faceStab L p.1 p.2) v]
      · apply (hzero _ _).mp
        change toricCheckPenalty (faceStab L p.1 p.2) v = 0
        linarith [checks p, hp (vertexStab L p.1 p.2) v, hp (faceStab L p.1 p.2) v]
    · intro h p
      rw [(hzero _ _).mpr (h _ (Subgroup.subset_closure (Or.inl ⟨p, rfl⟩))),
        (hzero _ _).mpr (h _ (Subgroup.subset_closure (Or.inr ⟨p, rfl⟩))), add_zero]
  · rw [← codespaceSubmodule_eq_of_toSubgroup_eq _ _ (toricStabilizerCode_subgroup_eq L)]
    exact (toricStabilizerCode L).finrank_codespace

end Coelestis.CondensedMatter
