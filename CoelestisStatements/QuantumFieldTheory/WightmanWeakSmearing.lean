import Mathlib

/-!
# QF-09 · Weak continuity of reconstructed smeared fields

On the cyclic polynomial domain, every matrix element of the smeared
field reduces to a correlator with polynomial insertions. If these
correlators are continuous in the chosen test-function topology, all
reconstructed field matrix elements are continuous on the same space.
The input continuity and the joint translation spectrum are not derived.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Weak operator-valued continuity on the reconstructed common domain. -/
theorem wightman_weak_smearing_continuous
    {A H T : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [TopologicalSpace T]
    (D : Submodule ℂ H) (π : A →ₐ[ℂ] Module.End ℂ D) (Ω : D)
    (ω : A → ℂ) (field : T → A)
    (hCyclic : Function.Surjective (fun a => π a Ω))
    (hAdjoint : ∀ (a : A) (x y : D),
      ⟪(x : H), ((π a y : D) : H)⟫_ℂ = ⟪((π (star a) x : D) : H), (y : H)⟫_ℂ)
    (hVac : ∀ a, ⟪(Ω : H), ((π a Ω : D) : H)⟫_ℂ = ω a)
    (hCorr : ∀ a b : A, Continuous (fun f => ω (star a * field f * b))) :
    ∀ x y : D, Continuous (fun f => ⟪(x : H), ((π (field f) y : D) : H)⟫_ℂ) := by
  sorry

end Coelestis.QuantumFieldTheory
