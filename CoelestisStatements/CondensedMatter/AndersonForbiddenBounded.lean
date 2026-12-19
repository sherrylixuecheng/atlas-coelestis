import Mathlib

/-!
# CD-07 · Bounded solutions decay in a deterministic forbidden half-line

With a uniform gap r+r⁻¹>2, a bounded solution is bounded by
its exponentially decaying boundary barrier. A positive excess
over that barrier would force a positive increment and then
at least linear growth. The boundedness condition replaces the
assumed vanishing boundary condition at infinity. The random
in-spectrum localization theorem remains separate.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

theorem anderson_forbidden_bounded_decay (V u : ℕ → ℝ) (E r M : ℝ)
    (hr : 0 < r) (hr₁ : r < 1)
    (hrec : ∀ n, u (n + 2) + u n = (E - V (n + 1)) * u (n + 1))
    (hgap : ∀ n, r + r⁻¹ ≤ |E - V (n + 1)|)
    (hM : ∀ n, |u n| ≤ M) (n : ℕ) :
    |u n| ≤ |u 0| * r ^ n := by
  sorry

end Coelestis.CondensedMatter
