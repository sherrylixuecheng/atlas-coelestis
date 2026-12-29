import CoelestisStatements.CriticalPhenomena.KramersWannierGridDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# CP-04 · Pressure differentiability at the self-dual Ising coupling

In the isotropic, zero-field square-lattice Onsager formula, put
`s = sinh (2K)` and `u = (s - 1) / √s`. The dispersion becomes
`arcosh (2 + u² - cos (2πt))`. At `u = 0` the momentum endpoints
are singular. Away from them the derivative in `u` is zero. A uniform
bound on the difference quotients permits integration of this derivative.

Consequently, if the square-grid pressure is identified with the Onsager
integral near the self-dual point, its derivative there is `√2`,
coming entirely from the explicit `log (2 sinh (2K)) / 2` term. The
spectral argument that identifies the physical pressure remains separate.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Coelestis.CriticalPhenomena

/-- The ordered or disordered Onsager dispersion written in the signed mass coordinate. -/
noncomputable def isingMassDispersion (u t : ℝ) : ℝ :=
  Real.arcosh (2 + u ^ 2 - Real.cos (2 * Real.pi * t))

/-- The momentum average of the Onsager dispersion has zero first derivative at zero mass. -/
theorem ising_massDispersion_integral_hasDerivAt :
    HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..1, isingMassDispersion u t) 0 0 := by
  sorry

/-- A local Onsager integral identification implies the exact pressure derivative at the
self-dual coupling. The input is the integral identity on an open neighborhood. -/
theorem sqGridFreeEnergy_hasDerivAt_critical_of_onsager
    (hOnsager : ∀ᶠ K in 𝓝 criticalCoupling,
      sqGridFreeEnergy K = Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t)) :
    HasDerivAt sqGridFreeEnergy (Real.sqrt 2) criticalCoupling := by
  sorry

end Coelestis.CriticalPhenomena
