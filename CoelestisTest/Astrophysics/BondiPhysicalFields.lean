import Coelestis.Astrophysics.BondiPhysicalFields

set_option autoImplicit false
namespace Coelestis.Astrophysics

example (p : BondiPhysicalParameters) :
    0 < bondiDensity p 1 1 ∧ 0 < bondiVelocity p 1 1 := by
  exact bondi_reconstruction_positive p (by norm_num) (by norm_num)

example (p : BondiPhysicalParameters) :
    4 * Real.pi * (p.sonicRadius * 1) ^ 2 * bondiDensity p 1 1 *
        bondiVelocity p 1 1 = p.massFlux := by
  simpa using bondi_reconstruction_continuity p (x := 1) (w := 1) (by norm_num) (by norm_num)

end Coelestis.Astrophysics

namespace Coelestis.Astrophysics

example (p : BondiPhysicalParameters) {r : ℝ} (hr : 0 < r) :
    0 < bondiPhysicalDensity p r ∧ 0 < bondiPhysicalVelocity p r := by
  exact bondiPhysicalFields_positive p hr

example (p : BondiPhysicalParameters) {r : ℝ} (hr : 0 < r) :
    4 * Real.pi * r ^ 2 * bondiPhysicalDensity p r * bondiPhysicalVelocity p r = p.massFlux := by
  exact bondiPhysicalFields_continuity p hr

example (p : BondiPhysicalParameters) {r : ℝ} (hr : 0 < r) :
    bondiPhysicalVelocity p r ^ 2 / 2 + p.c ^ 2 * Real.log (bondiPhysicalDensity p r) -
      p.G * p.M / r = p.c ^ 2 * Real.log p.ρinf := by
  exact bondiPhysicalFields_bernoulli p hr

end Coelestis.Astrophysics
