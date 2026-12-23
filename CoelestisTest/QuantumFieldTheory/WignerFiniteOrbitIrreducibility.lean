import Coelestis.QuantumFieldTheory.WignerFiniteOrbitIrreducibility

/-! QF-103 · Tests for `wigner_finite_orbit_irreducible` and
`wigner_single_mem_of_diagonal_invariant`.

Witness for the irreducibility theorem: the group `Perm Bool` acting on itself by left
multiplication (a free transitive two-point orbit through `o = 1`), the identity section,
the trivial little-group representation on `V = ℂ` (irreducible, being one-dimensional),
and the point-indicator characters, which separate the orbit. Every hypothesis except the
invariance of the subspace `W` is discharged; `W` is the universally quantified subject of
the theorem. Known answers: for this free action the orbit cocycle is trivial, and a
two-momentum invariant subspace containing the constant wave contains `δ_true`. -/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

private lemma regular_section (x : Equiv.Perm Bool) : (fun y => y) x • (1 : Equiv.Perm Bool) = x :=
  mul_one x

example (W : Submodule ℂ (Equiv.Perm Bool → ℂ))
    (hDiag : ∀ (a : Equiv.Perm Bool) (f : Equiv.Perm Bool → ℂ), f ∈ W →
      (fun x => (fun (a x : Equiv.Perm Bool) => if x = a then (1 : ℂ) else 0) a x • f x) ∈ W)
    (hAct : ∀ (g : Equiv.Perm Bool) (f : Equiv.Perm Bool → ℂ), f ∈ W →
      wignerInducedMap (V := ℂ) (1 : Equiv.Perm Bool) (fun y => y) regular_section 1 g f ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  wigner_finite_orbit_irreducible (V := ℂ) (A := Equiv.Perm Bool) (1 : Equiv.Perm Bool)
    (fun y => y) regular_section rfl 1
    (fun S _ => Ideal.eq_bot_or_top S)
    (fun (a x : Equiv.Perm Bool) => if x = a then (1 : ℂ) else 0)
    (fun x y hxy => ⟨x, by simp [hxy.symm]⟩) W hDiag hAct

-- Known answer: the orbit cocycle of a free action is trivial.
example (g x : Equiv.Perm Bool) :
    wignerOrbitCocycle (1 : Equiv.Perm Bool) (fun y => y) regular_section g x = 1 := by
  apply Subtype.ext
  change (g * x)⁻¹ * g * x = 1
  group

example (W : Submodule ℂ (Bool → ℂ))
    (hDiag : ∀ f ∈ W, (fun b : Bool => (if b then (1 : ℂ) else -1) * f b) ∈ W)
    (hBoth : (fun _ : Bool => (1 : ℂ)) ∈ W) :
    (fun b : Bool => if b then (1 : ℂ) else 0) ∈ W := by
  have hSep : ∀ x y : Bool, x ≠ y →
      ∃ _ : Unit, (if x then (1 : ℂ) else -1) ≠ (if y then (1 : ℂ) else -1) := by
    intro x y hxy
    refine ⟨(), ?_⟩
    cases x <;> cases y <;> simp_all <;> norm_num
  have h := wigner_single_mem_of_diagonal_invariant
    (fun (_ : Unit) (b : Bool) => if b then (1 : ℂ) else -1)
    hSep W (fun _ f hf => hDiag f hf) _ hBoth true
  have hEq : Pi.single true (1 : ℂ) = fun b : Bool => if b then (1 : ℂ) else 0 := by
    funext b
    cases b <;> simp [Pi.single_apply]
  rwa [hEq] at h

end Coelestis.QuantumFieldTheory
