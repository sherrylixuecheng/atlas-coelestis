import CoelestisStatements.MaterialsResponse.SpinWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# MR-09 · Bloch's low-temperature limit for the cosine magnon band

For positive exchange J, spin S and cubic lattice spacing a, integrate the
Bose occupation of the actual linear-spin-wave cosine dispersion across the
first cubic Brillouin zone. The measure includes the reciprocal-space factor
(2π)⁻³. Thermal energy is positive and approaches zero from above. With
stiffness D = J S a² the low-temperature density divided by (T / D)^{3/2}
has the Bloch coefficient ζ(3/2) (1 / (4π))^{3/2}.

The cosine dispersion bounds the quadratic energy from below on the entire
zone. Rescaling removes the volume factor, and dominated convergence uses
the existing small-wavevector stiffness and integrable quadratic Bose
kernel. The value at the zero mode is set to zero by the real division
convention and does not affect the volume integral. The finite-spin
Hamiltonian derivation in three dimensions and the thermodynamic limit
from discrete mode sums are outside this statement.
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.MaterialsResponse

local notation "K₃" => EuclideanSpace ℝ (Fin 3)

/-- The closed first Brillouin zone of the simple cubic lattice. -/
def spinWaveBrillouinZone (a : ℝ) : Set K₃ :=
  {k | ∀ i : Fin 3, |a * k i| ≤ Real.pi}

/-- Bose occupation for the existing cosine magnon dispersion. -/
noncomputable def spinWaveBoseOccupation (J S a T : ℝ) (k : K₃) : ℝ :=
  1 / (Real.exp (magnonEnergy J S a k / T) - 1)

/-- Magnon density per physical volume from the first Brillouin zone. -/
noncomputable def spinWaveBrillouinDensity (J S a T : ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ 3) *
    ∫ k in spinWaveBrillouinZone a, spinWaveBoseOccupation J S a T k

/-- At any positive thermal energy, the magnon occupation is integrable on
the first Brillouin zone. -/
theorem spin_wave_brillouin_occupation_integrable (J S a T : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) (hT : 0 < T) :
    IntegrableOn (spinWaveBoseOccupation J S a T) (spinWaveBrillouinZone a) := by
  sorry

/-- The original cosine dispersion yields the Bloch low-temperature coefficient
when integrated over the first Brillouin zone. -/
theorem spin_wave_brillouin_bloch_limit (J S a : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) :
    Tendsto (fun T => spinWaveBrillouinDensity J S a T / (T / (J * S * a ^ 2)) ^ ((3 : ℝ) / 2))
      (𝓝[>] 0) (𝓝 ((riemannZeta (3 / 2)).re * (1 / (4 * Real.pi)) ^ ((3 : ℝ) / 2))) := by
  sorry

end Coelestis.MaterialsResponse
