import CoelestisStatements.Elasticity.DislocationPileUpTip

/-!
# EA-13 · Comparison and uniqueness of ordered finite dislocation pile-ups

Like dislocations glide on a common straight slip line with a positive reciprocal
interaction coefficient and a common applied stress. The first site is pinned.
For two strictly ordered configurations, a positive maximum of their position
difference, given ordered pinned positions, makes the corresponding mobile
driving stress strictly larger in the first configuration. This proves comparison
and therefore uniqueness at fixed pin and force balance. Existence, continuum
limits, and the grain-size dependence of the number of dislocations remain separate.

For the straight slip-line model see Eshelby, Frank and Nabarro (1951),
DOI 10.1080/14786445108561060.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Ordered pin positions and ordered mobile driving stresses imply ordered positions. -/
theorem discretePileUp_position_comparison {n : ℕ} (x y : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hx : StrictMono x) (hy : StrictMono y) (hPin : x 0 ≤ y 0)
    (hDrive : ∀ i : Fin (n + 1), i ≠ 0 →
      discretePileUpDrive x A τ i ≤ discretePileUpDrive y A τ i) :
    ∀ i : Fin (n + 1), x i ≤ y i := by
  sorry

/-- Strictly ordered mobile equilibria with a common pinned position coincide. -/
theorem discretePileUp_equilibrium_unique {n : ℕ} (x y : Fin (n + 1) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hx : StrictMono x) (hy : StrictMono y) (hPin : x 0 = y 0)
    (hX : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0)
    (hY : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive y A τ i = 0) :
    x = y := by
  sorry

end Coelestis.Elasticity
