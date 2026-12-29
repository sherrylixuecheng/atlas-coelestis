import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology

/-!
# QF-229 · Euclidean effective energy of a positive spectral measure

The temporal correlator is the Laplace transform of a supplied Borel
measure on real energies. At times where the exponential tilt is
integrable on a neighborhood, its weighted moments differentiate under
the integral. The effective energy is the logarithmic decay rate. Its
slope is the negative centered variance under the normalized tilt.
Strict negativity is equivalent to the original measure not being
concentrated almost everywhere at one energy, and yields strict decrease
on the interior of the time domain.

The measure is supplied. This temporal statement leaves reconstruction
of the continuum spectral measure from field-theory axioms open.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Times with locally integrable Laplace weight, using the moment-generating
function's sign convention at the opposite parameter. -/
def euclideanSpectralTimeDomain (μ : Measure ℝ) : Set ℝ :=
  (fun t : ℝ => -t) ⁻¹' interior (integrableExpSet id μ)

/-- The Laplace-weighted spectral moment of order `k`. Order zero is the correlator. -/
noncomputable def euclideanSpectralMoment (μ : Measure ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ E, E ^ k * Real.exp (-t * E) ∂μ

/-- Mean energy under the normalized exponential tilt. -/
noncomputable def euclideanSpectralEffectiveEnergy (μ : Measure ℝ) (t : ℝ) : ℝ :=
  euclideanSpectralMoment μ 1 t / euclideanSpectralMoment μ 0 t

/-- Centered variance under the same normalized tilt. -/
noncomputable def euclideanSpectralVariance (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ E, (E - euclideanSpectralEffectiveEnergy μ t) ^ 2 * Real.exp (-t * E) ∂μ) /
    euclideanSpectralMoment μ 0 t

private theorem euclideanSpectralTimeDomain_open (μ : Measure ℝ) :
    IsOpen (euclideanSpectralTimeDomain μ) :=
  isOpen_interior.preimage continuous_neg

private theorem euclideanSpectralCorrelator_pos (μ : Measure ℝ) (hμ : μ ≠ 0) {t : ℝ}
    (ht : t ∈ euclideanSpectralTimeDomain μ) : 0 < euclideanSpectralMoment μ 0 t := by
  have hExp : Integrable (fun E : ℝ => Real.exp (-t * E)) μ :=
    interior_subset (s := integrableExpSet id μ) ht
  have h := mgf_pos' (X := id) hμ hExp
  simpa only [mgf, euclideanSpectralMoment, pow_zero, one_mul, id_eq] using h

/-- Differentiating a Laplace-weighted moment yields minus the next moment. -/
theorem euclidean_spectral_moment_hasDerivAt (μ : Measure ℝ) (k : ℕ) {t : ℝ}
    (ht : t ∈ euclideanSpectralTimeDomain μ) :
    HasDerivAt (euclideanSpectralMoment μ k) (-euclideanSpectralMoment μ (k + 1) t) t := by
  have ht' : -t ∈ interior (integrableExpSet id μ) := ht
  have hDeriv := (hasDerivAt_integral_pow_mul_exp_real ht' k).comp t (hasDerivAt_id' t).neg
  change HasDerivAt (fun s : ℝ => ∫ E, E ^ k * Real.exp (-s * E) ∂μ) _ t
  simpa only [Function.comp_def, id_eq, neg_mul, mul_one, mul_neg_one,
    euclideanSpectralMoment] using hDeriv

/-- The negative logarithmic derivative of the temporal correlator is the tilted mean energy. -/
theorem euclidean_spectral_effective_energy_log_derivative (μ : Measure ℝ) (hμ : μ ≠ 0)
    {t : ℝ} (ht : t ∈ euclideanSpectralTimeDomain μ) :
    HasDerivAt (fun s => -Real.log (euclideanSpectralMoment μ 0 s))
      (euclideanSpectralEffectiveEnergy μ t) t := by
  have hC := euclidean_spectral_moment_hasDerivAt μ 0 ht
  have hPos := euclideanSpectralCorrelator_pos μ hμ ht
  simpa only [euclideanSpectralEffectiveEnergy, zero_add, neg_div, neg_neg] using
    (hC.log hPos.ne').fun_neg

private theorem euclideanSpectralEffectiveEnergy_eq_cgf (μ : Measure ℝ) {t : ℝ}
    (ht : t ∈ euclideanSpectralTimeDomain μ) :
    euclideanSpectralEffectiveEnergy μ t = deriv (cgf id μ) (-t) := by
  have ht' : -t ∈ interior (integrableExpSet id μ) := ht
  simpa only [euclideanSpectralEffectiveEnergy, euclideanSpectralMoment, mgf,
    pow_zero, pow_one, one_mul, id_eq] using (deriv_cgf ht').symm

/-- The effective-energy slope is minus the exponentially tilted centered variance. -/
theorem euclidean_spectral_effective_energy_hasDerivAt (μ : Measure ℝ) (hμ : μ ≠ 0)
    {t : ℝ} (ht : t ∈ euclideanSpectralTimeDomain μ) :
    HasDerivAt (euclideanSpectralEffectiveEnergy μ) (-euclideanSpectralVariance μ t) t := by
  have ht' : -t ∈ interior (integrableExpSet id μ) := ht
  have hNear : euclideanSpectralEffectiveEnergy μ =ᶠ[𝓝 t] (fun s => deriv (cgf id μ) (-s)) :=
    ((euclideanSpectralTimeDomain_open μ).eventually_mem ht).mono
      (fun _ hs => euclideanSpectralEffectiveEnergy_eq_cgf μ hs)
  have hPos : 0 < mgf id μ (-t) := by
    simpa only [mgf, euclideanSpectralMoment, pow_zero, one_mul, id_eq] using
      euclideanSpectralCorrelator_pos μ hμ ht
  have hAnalytic : AnalyticAt ℝ (cgf id μ) (-t) := (analyticAt_mgf ht').log hPos
  have hSecond : HasDerivAt (deriv (cgf id μ)) (iteratedDeriv 2 (cgf id μ) (-t)) (-t) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hAnalytic.deriv.differentiableAt.hasDerivAt
  have hVar : iteratedDeriv 2 (cgf id μ) (-t) = euclideanSpectralVariance μ t := by
    rw [iteratedDeriv_two_cgf_eq_integral ht', ← euclideanSpectralEffectiveEnergy_eq_cgf μ ht]
    simp only [euclideanSpectralVariance, euclideanSpectralMoment, mgf, id_eq, pow_zero, one_mul]
  rw [hVar] at hSecond
  have hSlope : HasDerivAt (fun s => deriv (cgf id μ) (-s)) (-euclideanSpectralVariance μ t) t := by
    simpa only [Function.comp_def, neg_mul, mul_neg_one, mul_one, neg_neg] using
      hSecond.comp t (hasDerivAt_id' t).neg
  exact hSlope.congr_of_eventuallyEq hNear

private theorem euclideanSpectralCentered_integrable (μ : Measure ℝ) {t : ℝ}
    (ht : t ∈ euclideanSpectralTimeDomain μ) (c : ℝ) :
    Integrable (fun E => (E - c) ^ 2 * Real.exp (-t * E)) μ := by
  have ht' : -t ∈ interior (integrableExpSet id μ) := ht
  have hZero : Integrable (fun E => Real.exp (-t * E)) μ :=
    interior_subset (s := integrableExpSet id μ) ht'
  have hFirst : Integrable (fun E => E * Real.exp (-t * E)) μ := by
    simpa only [id_eq, pow_one] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht' 1
  have hSecond : Integrable (fun E => E ^ 2 * Real.exp (-t * E)) μ :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht' 2
  convert (hSecond.sub (hFirst.const_mul (2 * c))).add (hZero.const_mul (c ^ 2)) using 1
  funext E
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- The effective-energy slope is strictly negative exactly when no single energy
has full measure. -/
theorem euclidean_spectral_effective_energy_deriv_neg_iff (μ : Measure ℝ) (hμ : μ ≠ 0)
    {t : ℝ} (ht : t ∈ euclideanSpectralTimeDomain μ) :
    deriv (euclideanSpectralEffectiveEnergy μ) t < 0 ↔ ¬ ∃ c : ℝ, ∀ᵐ E ∂μ, E = c := by
  rw [(euclidean_spectral_effective_energy_hasDerivAt μ hμ ht).deriv, neg_lt_zero]
  let m := euclideanSpectralEffectiveEnergy μ t
  let q : ℝ → ℝ := fun E => (E - m) ^ 2 * Real.exp (-t * E)
  have hInt : Integrable q μ := euclideanSpectralCentered_integrable μ ht m
  have hNonneg : 0 ≤ q := fun E => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hCorrelator := euclideanSpectralCorrelator_pos μ hμ ht
  change 0 < (∫ E, q E ∂μ) / euclideanSpectralMoment μ 0 t ↔ _
  rw [div_pos_iff_of_pos_right hCorrelator]
  constructor
  · rintro hPos ⟨c, hc⟩
    have hFirst : euclideanSpectralMoment μ 1 t = c * euclideanSpectralMoment μ 0 t := by
      simp only [euclideanSpectralMoment, pow_one, pow_zero, one_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hc] with E hE
      rw [hE]
    have hMean : m = c := by
      change euclideanSpectralMoment μ 1 t / euclideanSpectralMoment μ 0 t = c
      rw [hFirst, mul_div_cancel_right₀ _ hCorrelator.ne']
    have hZero : q =ᵐ[μ] 0 := by
      filter_upwards [hc] with E hE
      simp [q, hE, hMean]
    have hIntegral := (integral_eq_zero_iff_of_nonneg hNonneg hInt).2 hZero
    exact hPos.ne' hIntegral
  · intro hSpread
    refine lt_of_le_of_ne (integral_nonneg hNonneg) ?_
    intro hZero
    have hAlmost := (integral_eq_zero_iff_of_nonneg hNonneg hInt).1 hZero.symm
    apply hSpread
    refine ⟨m, ?_⟩
    filter_upwards [hAlmost] with E hE
    have hSquare : (E - m) ^ 2 = 0 :=
      (mul_eq_zero.mp (show (E - m) ^ 2 * Real.exp (-t * E) = 0 from hE)).resolve_right
        (Real.exp_ne_zero _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSquare)

/-- An energy measure with no single almost-sure energy gives strict decrease on the
whole open domain of local exponential integrability. -/
theorem euclidean_spectral_effective_energy_strictAntiOn (μ : Measure ℝ) (hμ : μ ≠ 0)
    (hSpread : ¬ ∃ c : ℝ, ∀ᵐ E ∂μ, E = c) :
    StrictAntiOn (euclideanSpectralEffectiveEnergy μ) (euclideanSpectralTimeDomain μ) := by
  have hConvex : Convex ℝ (euclideanSpectralTimeDomain μ) :=
    (convex_integrableExpSet (X := (id : ℝ → ℝ)) (μ := μ)).interior.neg
  refine strictAntiOn_of_deriv_neg hConvex (fun _ ht => ?_) (fun t ht => ?_)
  · exact (euclidean_spectral_effective_energy_hasDerivAt μ hμ ht).continuousAt.continuousWithinAt
  · exact (euclidean_spectral_effective_energy_deriv_neg_iff μ hμ (interior_subset ht)).2 hSpread

end Coelestis.QuantumFieldTheory
