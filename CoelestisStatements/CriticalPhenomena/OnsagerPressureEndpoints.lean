import CoelestisStatements.CriticalPhenomena.OnsagerIsingLimit

/-!
# CP-05 · The temperature endpoints of the Onsager pressure formula

The isotropic square-lattice pressure is expressed in the variable
s = sinh(2K), for positive reduced coupling K. At the high-temperature
endpoint the logarithmic prefactor and the dispersion both have singular
terms. Bounding the cosine by one and rearranging the endpoint logarithms
shows that these terms cancel, leaving log 2. The same formula has an
exact s ↦ 1/s relation. It gives the zero-temperature normalization
P(K) − 2K → 0.

The pressure here is the closed Onsager formula. Identification with
the thermodynamic limit of the square-lattice Gibbs model is separate.
Source: Onsager (1944), DOI 10.1103/PhysRev.65.117.
Catalogue id: CP-05. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter MeasureTheory Set
open scoped Topology

/-- The isotropic Onsager pressure expression in the reduced coupling K. -/
noncomputable def onsagerPressureFormula (K : ℝ) : ℝ :=
  Real.log (2 * Real.sinh (2 * K)) / 2 +
    (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, onsagerDispersion K t

/-- In the high-temperature limit the pressure tends to the single-spin entropy. -/
theorem onsager_pressure_high_temperature :
    Tendsto onsagerPressureFormula (𝓝[>] (0 : ℝ)) (𝓝 (Real.log 2)) := by
  sorry

/-- At low temperature the pressure differs from the ground-state contribution by a vanishing term. -/
theorem onsager_pressure_low_temperature :
    Tendsto (fun K : ℝ => onsagerPressureFormula K - 2 * K) atTop (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
