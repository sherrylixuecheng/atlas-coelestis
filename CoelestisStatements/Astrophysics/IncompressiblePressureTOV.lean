import PhyslibAlpha.Relativity.General.Schwarzschild.IncompressibleSphere
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Hydrostatic equilibrium for the incompressible interior (AC-22)

Verify the Tolman–Oppenheimer–Volkoff pressure equation for the imported Schwarzschild
incompressible-sphere pressure. In units c = 1, absorb G into the enclosed mass
μ(r) = r³/(2 Rc²) and use 4πG = 3/(2ρ₀ Rc²). Positive radius strictly inside the surface
and the strict central-pressure bound keep every relevant denominator nonzero.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open GeneralRelativity

/-- The areal-radius pressure of the incompressible Schwarzschild interior solves TOV. -/
theorem incompressible_pressure_tov (S : IncompressibleSphere)
    (hBound : 1 / 3 < S.cosChia) {r : ℝ} (hr : 0 < r) (hrA : r < S.Ra) :
    let P := fun x => S.pressure (Real.arcsin (x / S.Rc))
    let m := r ^ 3 / (2 * S.Rc ^ 2)
    HasDerivAt P
      (-(S.ρ₀ + P r) * (m + (3 / (2 * S.ρ₀ * S.Rc ^ 2)) * r ^ 3 * P r) /
        (r * (r - 2 * m))) r := by
  sorry

end Coelestis.Astrophysics
