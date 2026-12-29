import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CoelestisStatements.CriticalPhenomena.KramersWannier
import CoelestisStatements.CriticalPhenomena.YangMagnetization

/-!
# CP-06 · Critical and low-temperature asymptotics of Yang's magnetization

Write K = β J and use the closed ordered-phase magnetization formula
(1 − sinh(2K)⁻⁴)^{1/8}. The base of the eighth root vanishes linearly
at K_c with derivative 8√2. At low temperature the inverse fourth power
is asymptotic to 16 exp(−8K), and the derivative of the eighth root at
one gives a deficit asymptotic to 2 exp(−8K).

The closed formula is the starting point of this module. Identification
with the magnetization of the physical infinite-volume plus phase
uses separate correlation, determinant and clustering results.
Source: Yang (1952), DOI 10.1103/PhysRev.85.808.
Catalogue id: CP-06. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter
open scoped Topology

/-- Yang's ordered-phase closed magnetization as a function of K = β J. -/
noncomputable def yangOrderedMagnetization (K : ℝ) : ℝ :=
  (1 - (Real.sinh (2 * K))⁻¹ ^ 4) ^ (1 / 8 : ℝ)

/-- The ordered-side critical magnetization has exponent 1/8 and an exact amplitude. -/
theorem yang_magnetization_critical_amplitude :
    Tendsto (fun t : ℝ => yangOrderedMagnetization (criticalCoupling + t) / t ^ (1 / 8 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((8 * Real.sqrt 2) ^ (1 / 8 : ℝ))) := by
  sorry

/-- The leading low-temperature magnetization deficit is 2 exp(−8K). -/
theorem yang_magnetization_low_temperature :
    Tendsto (fun K : ℝ => Real.exp (8 * K) * (1 - yangOrderedMagnetization K))
      atTop (𝓝 2) := by
  sorry

end Coelestis.CriticalPhenomena
