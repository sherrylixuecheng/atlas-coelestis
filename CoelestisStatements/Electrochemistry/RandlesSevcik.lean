import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# EC-17 · Randles–Ševčík scaling in the planar diffusion half-integral model

For reversible reduction at a planar electrode, consider semi-infinite linear diffusion
with equal diffusivities of the oxidized and reduced species, initially only oxidized
species in the bulk, and an ideal linear cathodic sweep from the remote past. The
Nernstian reduced surface fraction is `1 / (1 + exp(-u))`, with `u = u₀ + b t`
and `b = nF v / RT > 0`. The model uses the half-integral of its time derivative
with the kernel `1 / √(π s)` and the prefactor `nF A c √D`. Cathodic current
is positive in this convention.

The normalized half-integral is finite and positive: at each potential its kernel
is bounded by a multiple of `exp(-s) / √s` on positive lags. Substituting the
dimensionless lag `b s` in the dimensional integral extracts the factor `√b`.
The map `t ↦ u₀ + b t` is onto, so any attained normalized maximum yields the
dimensional peak with prefactor `nF A c √(nF D v / RT)`.

The PDE-to-half-integral reduction is the model input. The existence and numerical
value of the normalized peak, finite-start sweeps, and kinetic limitations are
outside the results here.
-/

open Set MeasureTheory

namespace Coelestis.Electrochemistry

set_option autoImplicit false
noncomputable section

/-- Derivative of the equal-diffusivity Nernstian reduced surface fraction
`1 / (1 + exp(-u))`, where `u` increases during reduction. -/
def reversibleSweepSlope (u : ℝ) : ℝ :=
  Real.exp (-u) / (1 + Real.exp (-u)) ^ 2

/-- Normalized cathodic response in the ideal sweep from the remote past. -/
def reversibleSweepResponse (u : ℝ) : ℝ :=
  (∫ s in Ioi (0 : ℝ), reversibleSweepSlope (u - s) / Real.sqrt s) / Real.sqrt Real.pi

/-- The normalized response is the positive integral of an integrable kernel. -/
theorem reversible_sweep_response_pos (u : ℝ) : 0 < reversibleSweepResponse u := by
  sorry

/-- Positive-sign cathodic current from the planar diffusion half-integral model.
The charge per mole is `nF`, the thermal energy per mole is `RT`, and
`u₀` is the dimensionless reducing potential at the time origin. -/
def reversibleSweepCurrent (nF A c D RT v u₀ t : ℝ) : ℝ :=
  nF * A * c * Real.sqrt D *
    ((∫ s in Ioi (0 : ℝ),
      ((nF * v / RT) * reversibleSweepSlope (u₀ + (nF * v / RT) * (t - s))) /
        Real.sqrt s) / Real.sqrt Real.pi)

/-- Change of variables from time lag to dimensionless potential lag. -/
theorem reversible_sweep_current_scaling {nF A c D RT v u₀ t : ℝ}
    (hD : 0 ≤ D) (hRate : 0 < nF * v / RT) :
    reversibleSweepCurrent nF A c D RT v u₀ t =
      nF * A * c * Real.sqrt (nF * D * v / RT) *
        reversibleSweepResponse (u₀ + (nF * v / RT) * t) := by
  sorry

/-- Any attained dimensionless peak gives a dimensional peak at the corresponding
time, with the exact Randles–Ševčík prefactor. -/
theorem reversible_sweep_peak {nF A c D RT v u₀ uPeak : ℝ}
    (hD : 0 ≤ D) (hRate : 0 < nF * v / RT) (hAmplitude : 0 ≤ nF * A * c)
    (hPeak : ∀ u, reversibleSweepResponse u ≤ reversibleSweepResponse uPeak) :
    IsGreatest (Set.range (reversibleSweepCurrent nF A c D RT v u₀))
      (nF * A * c * Real.sqrt (nF * D * v / RT) * reversibleSweepResponse uPeak) := by
  sorry

end
end Coelestis.Electrochemistry
