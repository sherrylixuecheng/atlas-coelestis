import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Irreducible

/-!
# NP-07 · Wigner SU(4) supermultiplet degeneracy

Assume a complex finite-dimensional nuclear model with an exact spin–isospin SU(4) action
commuting with the Hamiltonian. Each energy eigenspace then carries the symmetry. An irreducible
multiplet embedded equivariantly in the state space lies wholly at one energy as soon as any of
its nonzero states has that energy. Its dimension bounds the energy multiplicity from below.

The proof uses the invariance of the eigenspace and simplicity of its preimage in the irreducible
multiplet. Schur's lemma also gives scalar action on any finite-dimensional irreducible block
preserved by the Hamiltonian. This treats exact symmetry and assumes the representation data.
It does not classify nuclear multiplets, derive a nuclear force model, or estimate symmetry breaking.
-/

namespace Coelestis.NuclearPhysics

/-- Wigner's spin–isospin group on the four internal nucleon states. -/
abbrev WignerSU4 := Matrix.specialUnitaryGroup (Fin 4) ℂ

/-- The defining four-dimensional representation on the nucleon spin–isospin space. -/
noncomputable def wignerNucleonRepresentation :
    Representation ℂ WignerSU4 (Fin 4 → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp (Matrix.specialUnitaryGroup (Fin 4) ℂ).subtype

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Exact SU(4) symmetry preserves every energy eigenspace. -/
theorem wigner_energy_eigenspace_invariant (ρ : Representation ℂ WignerSU4 V)
    (H : ρ.IntertwiningMap ρ) (E : ℂ) (g : WignerSU4) {v : V}
    (hv : v ∈ Module.End.eigenspace H.toLinearMap E) :
    ρ g v ∈ Module.End.eigenspace H.toLinearMap E := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  change H (ρ g v) = E • ρ g v
  rw [H.isIntertwining, show H v = E • v from hv, map_smul]

/-- One nonzero energy eigenstate in an equivariantly embedded irreducible multiplet fixes
the common energy of the whole multiplet. -/
theorem wigner_supermultiplet_energy (ρ : Representation ℂ WignerSU4 V)
    (σ : Representation ℂ WignerSU4 W) [σ.IsIrreducible]
    (H : ρ.IntertwiningMap ρ) (j : σ.IntertwiningMap ρ) (E : ℂ)
    (w : W) (hw : w ≠ 0) (hE : j w ∈ Module.End.eigenspace H.toLinearMap E) (u : W) :
    j u ∈ Module.End.eigenspace H.toLinearMap E := by
  let S : Subrepresentation σ :=
    { toSubmodule := (Module.End.eigenspace H.toLinearMap E).comap j.toLinearMap
      apply_mem_toSubmodule := by
        intro g v hv
        change j v ∈ Module.End.eigenspace H.toLinearMap E at hv
        change j (σ g v) ∈ Module.End.eigenspace H.toLinearMap E
        rw [j.isIntertwining]
        exact wigner_energy_eigenspace_invariant ρ H E g hv }
  have hwS : w ∈ S := hE
  have htop : S = ⊤ := by
    rcases eq_bot_or_eq_top S with hbot | htop
    · rw [hbot] at hwS
      change w ∈ (⊥ : Submodule ℂ W) at hwS
      exact (hw (by simpa using hwS)).elim
    · exact htop
  have huS : u ∈ S := by rw [htop]; exact Submodule.mem_top
  exact huS

/-- The complex dimension of a multiplet bounds its energy multiplicity from below. -/
theorem wigner_supermultiplet_multiplicity [FiniteDimensional ℂ V] (ρ : Representation ℂ WignerSU4 V)
    (σ : Representation ℂ WignerSU4 W) [σ.IsIrreducible]
    (H : ρ.IntertwiningMap ρ) (j : σ.IntertwiningMap ρ)
    (hj : Function.Injective j) (E : ℂ) (w : W) (hw : w ≠ 0)
    (hE : j w ∈ Module.End.eigenspace H.toLinearMap E) :
    Module.finrank ℂ W ≤ Module.finrank ℂ (Module.End.eigenspace H.toLinearMap E) := by
  let J := j.toLinearMap.codRestrict (Module.End.eigenspace H.toLinearMap E)
    (wigner_supermultiplet_energy ρ σ H j E w hw hE)
  exact LinearMap.finrank_le_finrank_of_injective (f := J) fun _ _ h =>
    hj (congrArg Subtype.val h)

/-- An SU(4)-invariant Hamiltonian on an irreducible finite-dimensional block is scalar. -/
theorem wigner_irreducible_hamiltonian_scalar [FiniteDimensional ℂ V]
    (ρ : Representation ℂ WignerSU4 V) [ρ.IsIrreducible] (H : ρ.IntertwiningMap ρ) :
    ∃ E : ℂ, ∀ v : V, H v = E • v := by
  obtain ⟨E, hE⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 H
  refine ⟨E, fun v => ?_⟩
  rw [← hE]
  rfl

end Coelestis.NuclearPhysics
