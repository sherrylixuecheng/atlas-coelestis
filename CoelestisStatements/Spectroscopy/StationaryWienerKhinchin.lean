import CoelestisStatements.Spectroscopy.OpticalTransitionRate

/-!
# SP-13 · Wiener–Khinchin theorem from second moments

**Theory.** Wiener–Khinchin for a wide-sense stationary process: if a complex process
`D(t)` has autocorrelation `E[D(t) conj D(s)] = C(t - s)` depending only on the lag, and
`C ∈ L¹(ℝ)`, then the normalized expected periodogram
`(1/T) E|∫₀ᵀ D(t) e^{-2πiνt} dt|²` converges, as the window length `T → ∞` through the
reals, to the Fourier transform `𝓕 C ν = ∫ C(u) e^{-2πiνu} du`, and this spectrum is
real and nonnegative. (Angular frequency `ω` corresponds to `ν = ω/2π`.)

**Setting and assumptions.** A probability space `(Ω, P)` and a complex process
`D : Ω → ℝ → ℂ` with
* joint measurability of `(ω, t) ↦ D ω t` (a measurable process; this is what Fubini on
  `Ω × [0,T]²` needs, and it implies measurable time slices),
* finite second moments, `E|D(t)|² < ∞` for every `t`,
* wide-sense stationarity of the (uncentered) autocorrelation, `E[D(t) conj D(s)] = C(t-s)`,
* `C` integrable on `ℝ` (only for the limit and the spectrum).

No finite-window joint integrability is assumed: it is derived. Stationarity gives
`E|D(t)|² = Re C(0)` for every `t`, and `|D(t) conj D(s)| ≤ |D(t)|² + |D(s)|²`, so the
demodulated two-time product is integrable on `Ω × [0,T]²` for every `T` (Tonelli on the
measurable majorant). This discharges the `hJoint` hypothesis of SP-20/SP-23, whose
GPT-6.2 Sol modules are imported unchanged.

**Proof sketch.** Joint integrability as above; SP-23.1 then gives the triangular lag
representation `E|∫₀ᵀ …|² = ∫ max(T - |u|, 0) e^{-2πiνu} C(u) du` for every real `T`.
Divide by `T`; the weight `max(1 - |u|/T, 0)` lies in `[0,1]` and tends to `1`, so
dominated convergence (filter `atTop` on `ℝ`) gives the limit. Reality and nonnegativity
follow from SP-20.3 (limit of nonnegative periodograms).

**Not covered.** Processes with non-integrable correlation (spectral measures with atoms,
nonzero mean), the converse (Bochner/Herglotz) direction, sample-path (non-expected)
periodogram convergence.

Catalogue: SP-13 (parent), SP-13.10–SP-13.11; builds on SP-20.3, SP-23.1.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ComplexConjugate Topology FourierTransform

namespace Coelestis.Spectroscopy

/-- **Finite-window joint integrability from second moments.** For a jointly measurable,
wide-sense stationary process with finite second moments, the demodulated two-time product
is integrable on `Ω × [0,T]²` for every `T`. This is the `hJoint` hypothesis of SP-20/SP-23,
derived from `|D(t) conj D(s)| ≤ |D(t)|² + |D(s)|²` and `E|D(t)|² = Re C(0)`. -/
theorem stationary_joint_integrable_of_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → ℝ → ℂ) (C : ℝ → ℂ) (ν T : ℝ)
    (hMeas : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hL2 : ∀ t, Integrable (fun ω => ‖D ω t‖ ^ 2) P)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s)) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T)))) := by
  sorry

/-- **Wiener–Khinchin limit, model-free.** For a jointly measurable, wide-sense stationary
complex process with finite second moments and integrable autocorrelation `C`, the
normalized expected periodogram converges to `𝓕 C ν` as the window length `T → ∞`
through the reals. -/
theorem stationary_expected_periodogram_tendsto_atTop
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → ℝ → ℂ) (C : ℝ → ℂ) (ν : ℝ)
    (hMeas : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hL2 : ∀ t, Integrable (fun ω => ‖D ω t‖ ^ 2) P)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s))
    (hC : Integrable C) :
    Tendsto (fun T : ℝ => (T⁻¹ : ℝ) •
      (∫ ω, (↑(‖∫ t in Icc 0 T, demodulatedDipole D ν ω t‖ ^ 2) : ℂ) ∂P))
      atTop (𝓝 (𝓕 C ν)) := by
  sorry

/-- **Wiener–Khinchin spectrum, model-free.** Under the same hypotheses the Fourier
transform of the autocorrelation is real and nonnegative at every frequency. -/
theorem stationary_spectrum_real_nonneg_of_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → ℝ → ℂ) (C : ℝ → ℂ) (ν : ℝ)
    (hMeas : Measurable (fun p : Ω × ℝ => D p.1 p.2))
    (hL2 : ∀ t, Integrable (fun ω => ‖D ω t‖ ^ 2) P)
    (hStationary : ∀ t s, (∫ ω, D ω t * conj (D ω s) ∂P) = C (t - s))
    (hC : Integrable C) :
    (𝓕 C ν).im = 0 ∧ 0 ≤ (𝓕 C ν).re := by
  sorry

end Coelestis.Spectroscopy
