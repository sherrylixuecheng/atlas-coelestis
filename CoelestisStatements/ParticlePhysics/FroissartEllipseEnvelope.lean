import CoelestisStatements.ParticlePhysics.FroissartEllipticKernel

/-!
# PP-21 · Exponential partial-wave envelope from a positive ellipse sum

A lower bound for the angular kernel implies the exponential coefficient
estimate. The explicit elliptic base dominates exp(α/2) by a factorization.
The argument takes the bounded positive partial-wave expansion on the
ellipse axis as an assumption. Analytic continuation and the sharp
cross-section coefficient require separate arguments.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.ParticlePhysics

theorem froissart_elliptic_base_ge_exp (a : ℝ) :
    Real.exp (a / 2) ≤ Real.cosh a + Real.sinh a / 2 := by
  sorry

theorem froissart_ellipse_exponential_envelope (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hcap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (l : ℕ) (hl : l ∈ L) :
    A l ≤ 3 * M * Real.exp (-(a / 2) * l) := by
  sorry

theorem froissart_ellipse_envelope_at_zero (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hcap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (hl : 0 ∈ L) : A 0 ≤ 3 * M := by
  sorry

end Coelestis.ParticlePhysics
