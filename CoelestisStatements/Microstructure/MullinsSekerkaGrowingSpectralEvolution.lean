import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import CoelestisStatements.Microstructure.MullinsSekerkaGrowingRadiusAmplitude
import CoelestisStatements.Microstructure.MullinsSekerkaSpectralSemigroup

/-!
# MK-12 · Nonautonomous spectral evolution along a spherical radius

For the one-sided quasistatic linearization of Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607,
the instantaneous shape rate depends on the current reference radius.
On a compact interval with a continuous supernucleation radius,
positive capillarity gives a common upper bound on all rates.
Exponentiating each time integral therefore gives bounded two-time
operators on the whole sphere Hilbert sum. The operators compose
across adjacent intervals and reproduce every shape-sector exponent.

When the radius also satisfies the radial Stefan law, the integrated
exponent is exactly the logarithmic amplification difference already
obtained for a growing sphere. Degrees zero and one are fixed in the
ambient extension. The setting is an explicitly supplied spherical
trajectory and its linearized shape dynamics. The orthogonal sectors
come from Apache-2.0 `gleason-theorem-lean`, pinned to upstream
commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set SphericalHarmonics
open scoped Topology

namespace Coelestis.Microstructure

/-- The logarithmic amplification obtained by integrating the
instantaneous rate along the prescribed reference radius. -/
noncomputable def mullinsSekerkaIntegratedSpectralRate
    (Δ Γ M : ℝ) (R : ℝ → ℝ) (degree : ℕ) (s t : ℝ) : ℝ :=
  ∫ v in s..t, mullinsSekerkaSpectralRate Δ Γ (R v) M degree

/-- A uniform bound for all degrees when the radius exceeds 2Γ/Δ. -/
noncomputable def mullinsSekerkaGrowingSpectralBound (Δ Γ M : ℝ) : ℝ :=
  M * Δ ^ 2 / (4 * Γ * (2 * Γ / Δ))

/-- A continuous supernucleation radius gives bounded two-time
evolution on each compact interval, with exact sector multipliers. -/
theorem mullinsSekerka_growing_spectral_evolution
    (Δ Γ M a b : ℝ) (R : ℝ → ℝ) (hΔ : 0 < Δ) (hΓ : 0 < Γ) (hM : 0 ≤ M)
    (hR : ContinuousOn R (Icc a b)) (hDrive : ∀ v ∈ Icc a b, 0 < Δ * R v - 2 * Γ) :
    let J := sectorL2_isHilbertSum.linearIsometryEquiv
    let rateIntegral := mullinsSekerkaIntegratedSpectralRate Δ Γ M R
    ∃ U : (s t : Icc a b) → s ≤ t → L2S2 →L[ℝ] L2S2,
      (∀ s, U s s le_rfl = ContinuousLinearMap.id ℝ L2S2) ∧
      (∀ r s t (hrs : r ≤ s) (hst : s ≤ t), U r t (hrs.trans hst) = (U s t hst).comp (U r s hrs)) ∧
      (∀ s t (hst : s ≤ t), ‖U s t hst‖ ≤
        Real.exp (((t : ℝ) - s) * mullinsSekerkaGrowingSpectralBound Δ Γ M)) ∧
      (∀ s t (hst : s ≤ t) x degree, J (U s t hst x) degree =
        Real.exp (rateIntegral degree s t) • J x degree) ∧
      (∀ s t (hst : s ≤ t) (degree : ℕ) (u : sectorL2 degree),
        U s t hst (u : L2S2) = Real.exp (rateIntegral degree s t) • (u : L2S2)) := by
  sorry

/-- On a radial Stefan trajectory the integrated rate in each shape
degree equals the logarithmic primitive of the scalar growing-radius law. -/
theorem mullinsSekerka_growing_integrated_rate_eq_radius_primitive
    (m : ℕ) (Δ Γ M a b : ℝ) (hm : 0 < m) (R : ℝ → ℝ)
    (hR : ∀ v ∈ Ioo a b, 0 < R v) (hDrive : ∀ v ∈ Ioo a b, 0 < Δ * R v - 2 * Γ)
    (hRadial : ∀ v ∈ Ioo a b, HasDerivAt R (M * mullinsSekerkaBaseGradient Δ Γ (R v)) v)
    (s t : ℝ) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    mullinsSekerkaIntegratedSpectralRate Δ Γ M R (m + 1) s t =
      mullinsSekerkaRadiusModePrimitive m Δ Γ (R t) -
        mullinsSekerkaRadiusModePrimitive m Δ Γ (R s) := by
  sorry


/-- At every interior end time the constructed multiplier solves the
instantaneous scalar evolution in its own spherical degree. -/
theorem mullinsSekerka_growing_spectral_multiplier_hasDerivAt
    (Δ Γ M a b : ℝ) (R : ℝ → ℝ) (hR : ContinuousOn R (Icc a b)) (hPos : ∀ v ∈ Icc a b, 0 < R v)
    (degree : ℕ) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    HasDerivAt (fun v => Real.exp (mullinsSekerkaIntegratedSpectralRate Δ Γ M R degree s v))
      (Real.exp (mullinsSekerkaIntegratedSpectralRate Δ Γ M R degree s t) *
        mullinsSekerkaSpectralRate Δ Γ (R t) M degree) t := by
  sorry

end Coelestis.Microstructure
