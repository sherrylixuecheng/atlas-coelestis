import Coelestis.ParticlePhysics.FroissartEllipseEnvelope
set_option autoImplicit false
namespace Coelestis.ParticlePhysics
/-- Human reference: Froissart's analyticity ellipse bound, Phys. Rev. 123
(1961), 1053, https://doi.org/10.1103/PhysRev.123.1053. -/
theorem froissart_parent_ellipse_envelope (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hcap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (l : ℕ) (hl : l ∈ L) : A l ≤ 3 * M * Real.exp (-(a / 2) * l) :=
  froissart_ellipse_exponential_envelope a M ha hM L A hA hcap l hl
end Coelestis.ParticlePhysics
