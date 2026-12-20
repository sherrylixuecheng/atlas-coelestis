import CoelestisStatements.Plasma.WoltjerHilbertRigidity

/-!
# PL-12 · Honest assembly of helicity invariance and the Hilbert-space minimum

This theorem combines the supplied helicity invariant along a trajectory with
the compact self-adjoint inverse-curl minimum theorem.  The admissible field
space, compact operator, sharp positive Rayleigh bound, and invariance are
explicit hypotheses.  It therefore covers an idealized finite or compact
spectral model and does not assert existence or completeness for general MHD.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Coelestis.Plasma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A conserved nonnegative helicity trajectory has a force-free global minimum
of twice the energy under the same helicity constraint. -/
theorem woltjer_honest_assembly
    (K : H →L[ℝ] H) (hc : IsCompactOperator K)
    (hs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) {L : ℝ} (hp : 0 < L)
    (hub : ∀ x, ⟪K x, x⟫ ≤ L * ‖x‖ ^ 2)
    (hsharp : ∀ ε : ℝ, 0 < ε → ∃ x, ‖x‖ = 1 ∧ L - ε < ⟪K x, x⟫)
    (x : ℝ → H) {h : ℝ} (hh : 0 ≤ h)
    (hInvariant : ∀ t, ⟪K (x t), x t⟫ = h) :
    ∃ xMin : H, K xMin = L • xMin ∧ ⟪K xMin, xMin⟫ = h ∧
      ‖xMin‖ ^ 2 = h / L ∧ ∀ t, ‖xMin‖ ^ 2 ≤ ‖x t‖ ^ 2 := by
  obtain ⟨xMin, hEig, hHel, hNorm, hMin⟩ :=
    woltjer_compact_minimizer K hc hs hp hub hsharp hh
  refine ⟨xMin, hEig, hHel, hNorm, ?_⟩
  intro t
  exact hMin (x t) (hInvariant t)

end Coelestis.Plasma
