import CoelestisStatements.QuantumFieldTheory.WignerOrbitInduction

/-!
# QF-02 · Irreducibility of finite momentum-orbit induction

Consider a finite transitive momentum orbit. Translations act by scalar
characters on each fiber and separate distinct orbit points. A finite
sequence of linear combinations of the translation operators extracts
each individual momentum component from every invariant subspace.
An irreducible little-group action on the base fiber then generates the
whole induced space by transport along the orbit. This proves the finite
orbit induction step. Continuous orbits require spectral projections
and measurable direct integrals in place of these finite projections.
-/

set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.QuantumFieldTheory

/-- Invariance under separating diagonal actions implies invariance under
each momentum-coordinate projection, even if no single action separates
all the momenta at once. -/
theorem wigner_single_mem_of_diagonal_invariant {X A V : Type*} [Fintype X]
    [DecidableEq X] [AddCommGroup V] [Module ℂ V]
    (χ : A → X → ℂ) (hSep : ∀ x y, x ≠ y → ∃ a, χ a x ≠ χ a y)
    (W : Submodule ℂ (X → V))
    (hDiag : ∀ a f, f ∈ W → (fun x => χ a x • f x) ∈ W)
    (f : X → V) (hf : f ∈ W) (p : X) : Pi.single p (f p) ∈ W := by
  sorry

/-- If the little-group representation has no proper nonzero invariant
subspace, its finite orbit induction is irreducible under the separating
translations and the transitive orbital action. -/
theorem wigner_finite_orbit_irreducible {G X V A : Type*} [Group G] [MulAction G X]
    [Fintype X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (o : X) (s : X → G) (hs : ∀ x, s x • o = x) (hs₀ : s o = 1)
    (ρ : MulAction.stabilizer G o →* (V ≃ₗᵢ[ℂ] V))
    (hIrr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) → S = ⊥ ∨ S = ⊤)
    (χ : A → X → ℂ) (hSep : ∀ x y, x ≠ y → ∃ a, χ a x ≠ χ a y)
    (W : Submodule ℂ (X → V))
    (hDiag : ∀ a f, f ∈ W → (fun x => χ a x • f x) ∈ W)
    (hAct : ∀ g f, f ∈ W → wignerInducedMap o s hs ρ g f ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  sorry

end Coelestis.QuantumFieldTheory
