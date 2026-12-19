import Coelestis.NuclearPhysics.WignerSupermultiplet
import Mathlib.Tactic.NormNum

/-!
# NP-07 · Finite witnesses for Wigner SU(4) symmetry

The scalar Hamiltonian of energy 2 commutes with the defining four-dimensional action.
The central rotation `-1 ∈ SU(4)` sends the first basis state to its negative,
and both are in the energy-2 eigenspace. A one-dimensional trivial representation
provides an irreducible example for the multiplicity bound.
-/

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics
open Matrix

private noncomputable def Htwo :
    wignerNucleonRepresentation.IntertwiningMap wignerNucleonRepresentation := (2 : ℂ) • 1

private noncomputable def minusIdentity : WignerSU4 :=
  ⟨-(1 : Matrix (Fin 4) (Fin 4) ℂ), mem_specialUnitaryGroup_iff.mpr
    ⟨by rw [mem_unitaryGroup_iff]; simp, by rw [det_neg]; norm_num⟩⟩

private def firstState : Fin 4 → ℂ := Pi.single 0 1

example : firstState ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 4)
  simp [firstState] at h0

example : wignerNucleonRepresentation minusIdentity firstState = -firstState := by
  change (- (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ firstState = -firstState
  rw [neg_mulVec, one_mulVec]

example : firstState ∈ Module.End.eigenspace Htwo.toLinearMap 2 := by
  rw [Module.End.mem_eigenspace_iff]
  rfl

example : wignerNucleonRepresentation minusIdentity firstState ∈
    Module.End.eigenspace Htwo.toLinearMap 2 := by
  apply wigner_energy_eigenspace_invariant
  rw [Module.End.mem_eigenspace_iff]
  rfl

example : Module.finrank ℂ (Module.End.eigenspace Htwo.toLinearMap 2) = 4 := by
  have htop : Module.End.eigenspace Htwo.toLinearMap 2 = ⊤ := by
    apply top_unique
    intro v _
    rw [Module.End.mem_eigenspace_iff]
    rfl
  rw [htop, finrank_top]
  simp

private def singlet : Representation ℂ WignerSU4 ℂ := Representation.trivial ℂ WignerSU4 ℂ

private instance : singlet.IsIrreducible := by
  have : Nontrivial (Subrepresentation singlet) :=
    ⟨⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
  refine ⟨fun S => ?_⟩
  rcases eq_bot_or_eq_top S.toSubmodule with h | h
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (Subrepresentation.toSubmodule_injective h)

example : 1 ≤ Module.finrank ℂ
    (Module.End.eigenspace (((2 : ℂ) • 1 : singlet.IntertwiningMap singlet).toLinearMap) 2) := by
  have hE : (1 : ℂ) ∈ Module.End.eigenspace
      (((2 : ℂ) • 1 : singlet.IntertwiningMap singlet).toLinearMap) 2 := by
    rw [Module.End.mem_eigenspace_iff]
    rfl
  simpa using wigner_supermultiplet_multiplicity singlet singlet ((2 : ℂ) • 1) 1
    (fun _ _ h => h) 2 1 one_ne_zero hE

end CoelestisTest.NuclearPhysics
