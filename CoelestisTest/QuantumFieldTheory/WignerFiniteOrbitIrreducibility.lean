import Coelestis.QuantumFieldTheory.WignerFiniteOrbitIrreducibility

/-! QF-02 · A two-momentum diagonal action distinguishes the two
momenta. An invariant subspace containing a wave with amplitude one at
both momenta contains the wave supported solely at the positive label. -/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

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
