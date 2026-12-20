import CoelestisStatements.Plasma.WoltjerAssembly

/-! PL-12 parent declaration under the explicit compact-model contract. -/
set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Coelestis.Plasma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

theorem woltjer_parent_assembly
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
