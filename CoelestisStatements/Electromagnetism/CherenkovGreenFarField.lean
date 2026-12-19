import CoelestisStatements.Electromagnetism.FrankTammRadiationFlux

/-!
# EL-45 · Outgoing Green far field of a finite straight track

At fixed track duration and observation direction, a source position
z on the track has distance d from the observer. The limits d/R → 1
and d−R → −u z give the normalized outgoing Green amplitude, including
1/(4π), after radius scaling and removal of the common outgoing phase.
Transverse projection of the axial current gives the electric amplitude
in the existing Frank–Tamm radiation-zone calculation. This concerns
the finite straight-current contribution with the outgoing scalar
Green kernel, and then the sequential long-track limit of its far-field
model. Endpoint charge conservation and the full inverse Fourier
Poynting normalization are separate.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Filter MeasureTheory
open scoped Topology

/-- Distance to an axial source at z, with observer radius R and direction cosine u. -/
noncomputable def cherenkovTrackDistance (R u z : ℝ) : ℝ :=
  Real.sqrt ((R - u * z) ^ 2 + (1 - u ^ 2) * z ^ 2)

/-- Distance and residual phase in the radiation-zone limit. -/
theorem cherenkov_track_distance_tendsto (u z : ℝ) (hu : |u| ≤ 1) :
    Tendsto (fun R => cherenkovTrackDistance R u z / R) atTop (𝓝 1) ∧
    Tendsto (fun R => cherenkovTrackDistance R u z - R) atTop (𝓝 (-(u * z))) := by
  sorry

/-- Scaled Green integral after factoring out the common outgoing phase. -/
noncomputable def cherenkovScaledTrackGreen (T ω κ v u R : ℝ) : ℂ :=
  ∫ s in -T..T,
    ((R / (4 * Real.pi * cherenkovTrackDistance R u (v * s)) : ℝ) : ℂ) *
      Complex.exp (((ω * s + κ * (cherenkovTrackDistance R u (v * s) - R) : ℝ) : ℂ) * Complex.I)

/-- The scalar Green integral produces the finite-track amplitude and
its precise far-field prefactor. -/
theorem cherenkov_scaled_track_green_tendsto (T ω κ v u : ℝ)
    (hT : 0 ≤ T) (hu : |u| ≤ 1) :
    Tendsto (cherenkovScaledTrackGreen T ω κ v u) atTop
      (𝓝 (((1 / (4 * Real.pi) : ℝ) : ℂ) * cherenkovTrackAmplitude T (ω - κ * v * u))) := by
  sorry

/-- The transverse current contribution before the observation radius tends to infinity. -/
noncomputable def cherenkovGreenTransverseE (q μ ω κ v T u R : ℝ) (i : Fin 3) : ℂ :=
  ((μ * ω * q * v * cherenkovPolarSine u : ℝ) : ℂ) * Complex.I *
    cherenkovScaledTrackGreen T ω κ v u R *
    (![ -(u : ℂ), 0, (cherenkovPolarSine u : ℂ)] : Fin 3 → ℂ) i

/-- The Green calculation yields the same electric amplitude used in the
long-track Poynting-flux derivation. -/
theorem cherenkov_green_transverse_field_tendsto (q μ ω κ v T u : ℝ)
    (hT : 0 ≤ T) (hu : |u| ≤ 1) :
    Tendsto (cherenkovGreenTransverseE q μ ω κ v T u) atTop
      (𝓝 (cherenkovRadiationE q μ ω κ v T u)) := by
  sorry

end Coelestis.Electromagnetism
