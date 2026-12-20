import CoelestisStatements.ParticlePhysics.FroissartEllipseEnvelope
import Mathlib
set_option autoImplicit false
namespace Coelestis.ParticlePhysics
theorem froissart_parent_ellipse_envelope (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hcap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (l : ℕ) (hl : l ∈ L) : A l ≤ 3 * M * Real.exp (-(a / 2) * l) := by
  exact froissart_ellipse_exponential_envelope a M ha hM L A hA hcap l hl
end Coelestis.ParticlePhysics
