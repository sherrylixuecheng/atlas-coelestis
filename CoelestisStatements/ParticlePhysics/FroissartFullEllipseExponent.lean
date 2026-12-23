import CoelestisStatements.ParticlePhysics.FroissartEllipticKernel

/-!
# PP-21 · Full exponential rate of the positive ellipse kernel

Near the maximum at the angular origin, the angular base differs from
exp(a) by at most a quadratic error. Restrict the angular integral to
the interval of width 1/√(l+1), and use Bernoulli's inequality to retain
a fixed fraction of exp(a l). This gives a partial-wave envelope with
the full ellipse exponent and an explicit square-root prefactor.
Positivity and a cap on the ellipse-axis expansion are assumed. The
analytic continuation of a scattering amplitude, optimal cross-section
coefficient and the Pomeranchuk limit still require separate arguments.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ParticlePhysics

/-- The positive ellipse kernel has the full exponential lower rate. -/
theorem elliptic_legendre_full_exponent (a : ℝ) (ha : 0 ≤ a) (l : ℕ) :
    Real.exp (a * l) / (2 * Real.pi * Real.sqrt ((l : ℝ) + 1)) ≤
      ellipticLegendreKernel a l := by
  sorry

/-- A bounded positive ellipse sum gives an exponential coefficient estimate
with exponent a and prefactor proportional to √(l+1). -/
theorem froissart_ellipse_full_exponent (a M : ℝ) (ha : 0 ≤ a)
    (L : Finset ℕ) (A : ℕ → ℝ) (hA : ∀ l ∈ L, 0 ≤ A l)
    (hCap : (∑ l ∈ L, A l * ellipticLegendreKernel a l) ≤ M)
    (l : ℕ) (hl : l ∈ L) :
    A l ≤ (2 * Real.pi * Real.sqrt ((l : ℝ) + 1)) * M * Real.exp (-(a * l)) := by
  sorry

end Coelestis.ParticlePhysics
