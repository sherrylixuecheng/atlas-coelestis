import CoelestisStatements.AdvancedQuantum.AharonovBohmHalfIntegerRegularity
import CoelestisStatements.AdvancedQuantum.AharonovBohmPlanarAmplitude
import CoelestisStatements.AdvancedQuantum.AharonovBohmComplexDeficiency

/-!
# Aharonov–Bohm effect: planar partial-wave assembly (QA-11)

Theory. Aharonov and Bohm (1959; Ehrenberg and Siday 1949): a charged particle moving in the plane
outside an infinitely thin solenoid of flux `α` (in units of the flux quantum) is scattered although
the field vanishes on its path. In the channel of angular momentum `m` the radial equation has order
`ν = |m − α|`; the regular solution fixes the partial-wave phase shift
`δ_m = (|m| − |m − α|)π/2`, and the Abel-summed planar amplitude gives the cross section
`sin²(πα) / (2πk sin²(θ/2))` off the forward ray.

This module only imports. Every result is anchored directly in the module that proves it; there
are no wrappers. It is the comparator root that gathers, under one module:

* `AharonovBohmHalfFluxRegular` (`ab_half_flux_regular_unique`, `ab_half_flux_channel_out_in`): half flux, channels `m = 0, 1`.
* `AharonovBohmHalfIntegerChannels` (`abRiccatiBessel_radial`, `ab_half_integer_regular_unique`, `ab_half_integer_channel_out_in`) and `AharonovBohmHalfIntegerRegularity`
  (`abs_abRiccatiBessel_le`, `ab_half_integer_regular_exists_unique`): every half-integer order `n + 1/2` (Riccati–Bessel profiles).
* `AharonovBohmGeneralFluxRegular` (QA-11.1–QA-11.2): every real order, asymptotic standing wave and
  uniqueness of the regular solution.
* `AharonovBohmBesselRegular` (`ab_bessel_series_regular`): the `J_ν` series is a regular solution.
* `AharonovBohmBesselPoisson` (QA-11.3–QA-11.4): Poisson's integral, order `0`, every flux.
* `AharonovBohmBesselPhase` (QA-11.5): the asymptotic phase `νπ/2 + π/4`.
* `AharonovBohmPlanarAmplitude` (QA-11.6–QA-11.7): phase shifts and the planar amplitude and cross
  section (reusing `AharonovBohmAbelScattering` and `AharonovBohmAngularCrossSection`).
* `AharonovBohmChannelDomain` (QA-11.8): at non-integer flux exactly the channels `m = ⌊α⌋, ⌊α⌋ + 1`
  are limit circle at the puncture.
* `AharonovBohmIntegerOrder` (QA-11.9): for every real order `ν ≥ 0` the bounded / finite-energy
  (Friedrichs) solution is `J_ν`, order `0` included.
* `AharonovBohmWeylEndpoints` (QA-11.10–QA-11.12): limit point at `∞`, limit circle at `0` iff `ν < 1`
  (global form), and the pointwise Weyl classification of each channel.
* `AharonovBohmComplexDeficiency` (QA-11.13–QA-11.16): at complex energy, global existence, limit point
  at `∞` for `Im z ≠ 0`, limit circle at `0` iff `ν < 1`, and the deficiency index of each channel as
  a count of `L²((0, ∞), r dr)` solutions (`1` for `ν < 1`, `0` for `ν ≥ 1`).

Hypotheses are those of the anchored theorems (`k > 0`; boundedness of the channel solution on
`(0, 1]`; `0 ≤ α < 1` and `sin(θ/2) ≠ 0` for the planar amplitude).

Not covered: the `L²` channel and planar operators and their self-adjoint extensions (the deficiency
indices are proved only as solution counts; the Friedrichs extension and other boundary conditions are
not built); the forward distributional part of the amplitude (QA-57); the wave-packet justification
that `|f|²` is the cross section.

Catalogue id: QA-11. Written by Claude Opus 5.5 medium.
-/
