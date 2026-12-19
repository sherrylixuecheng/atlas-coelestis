import CoelestisStatements.ParticlePhysics.FroissartEllipticKernel

/-!
# PP-23 · The elliptic Laplace kernel obeys the Legendre recurrence

The elliptic kernel used in the positive partial-wave tail bound satisfies
the Legendre initial conditions and three-term recurrence on the real
ellipse axis. The recurrence follows by integrating a total derivative
whose sine factor vanishes at the two endpoints. This identifies the kernel
with the normalized Legendre sequence wherever that sequence is defined by
the recurrence. The amplitude's partial-wave expansion on the ellipse and
the Pomeranchuk theorem remain separate.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ParticlePhysics

/-- The first two Legendre values on the real ellipse axis. -/
theorem ellipticLegendreKernel_initial (a : ℝ) :
    ellipticLegendreKernel a 0 = 1 ∧ ellipticLegendreKernel a 1 = Real.cosh a := by
  sorry

/-- The positive elliptic Laplace integral satisfies the Legendre recurrence. -/
theorem ellipticLegendreKernel_recurrence (a : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) * ellipticLegendreKernel a (n + 2) =
      (2 * n + 3) * Real.cosh a * ellipticLegendreKernel a (n + 1) -
        ((n : ℝ) + 1) * ellipticLegendreKernel a n := by
  sorry

end Coelestis.ParticlePhysics
