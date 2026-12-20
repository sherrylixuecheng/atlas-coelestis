import Coelestis.Plasma.WoltjerAssembly

/-! PL-12 parent alias with the same explicit compact-model contract. -/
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
      ‖xMin‖ ^ 2 = h / L ∧ ∀ t, ‖xMin‖ ^ 2 ≤ ‖x t‖ ^ 2 :=
  woltjer_honest_assembly K hc hs hp hub hsharp x hh hInvariant

end Coelestis.Plasma
