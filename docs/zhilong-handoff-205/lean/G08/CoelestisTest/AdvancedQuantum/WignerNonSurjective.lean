import Coelestis.AdvancedQuantum.WignerNonSurjective
import Coelestis.AdvancedQuantum.WignerTheorem

/-! Tests for the QA-03 counterexample. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.AdvancedQuantum

/-- Consistency with the finite-dimensional theorem: there a linear isometry is always onto. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : E →ₗᵢ[ℂ] E) : Function.Surjective S := by
  by_contra h
  obtain ⟨hPres, hNot⟩ := nonsurjective_isometry_not_wigner S h
  exact hNot (wigner_theorem S hPres)

/-- The hypothesis of `nonsurjective_isometry_not_wigner` is satisfiable. -/
example : ∃ S : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ¬ Function.Surjective S :=
  exists_nonsurjective_isometry default

end Coelestis.AdvancedQuantum
