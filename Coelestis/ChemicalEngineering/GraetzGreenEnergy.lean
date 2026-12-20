import Coelestis.ChemicalEngineering.GraetzRadialGreenInverse

/-!
# CE-10 · Weighted energy of the radial Graetz Green inverse

For the unit-radius Hagen–Poiseuille tube with regular axis and zero wall
profile, the Green inverse on continuous sources is symmetric with
respect to the Poiseuille weight. Integrating the derivative of the
product of one accumulated source and the other Green profile gives a
bilinear energy identity. Its quadratic form is strictly positive for
continuous sources that are nonzero in the tube interior. A compact
operator on the weighted Hilbert space and spectral completeness require
separate constructions.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.ChemicalEngineering

private theorem accumulation_hasDerivAt (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (graetzRadialAccumulation f) (graetzRadialWeight r * f r) r := by
  have hSource : Continuous (fun s => graetzRadialWeight s * f s) := by
    unfold graetzRadialWeight
    fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hSource.intervalIntegrable _ _)
    hSource.aestronglyMeasurable.stronglyMeasurableAtFilter hSource.continuousAt

/-- The continuous-source Green pairing equals the symmetric radial energy. -/
theorem graetz_radial_green_bilinear_energy (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzRadialGreen g r) =
      ∫ r in (0 : ℝ)..1, r * (graetzRadialAccumulation f r / r) *
        (graetzRadialAccumulation g r / r) := by
  let F (r : ℝ) := graetzRadialAccumulation f r / r
  let G (r : ℝ) := graetzRadialAccumulation g r / r
  have hF : Continuous F := graetz_radial_source_quotient_continuous f hf
  have hG : Continuous G := graetz_radial_source_quotient_continuous g hg
  have hProfile (r : ℝ) : HasDerivAt (graetzRadialGreen g) (-G r) r :=
    intervalIntegral.integral_hasDerivAt_left (hG.intervalIntegrable _ _)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hProduct (r : ℝ) :
      HasDerivAt (fun s => graetzRadialAccumulation f s * graetzRadialGreen g s)
        (graetzRadialWeight r * f r * graetzRadialGreen g r - r * F r * G r) r := by
    have hFlux : r * F r = graetzRadialAccumulation f r := by
      by_cases hr : r = 0
      · simp [hr, graetzRadialAccumulation]
      · exact mul_div_cancel₀ _ hr
    apply ((accumulation_hasDerivAt f hf r).mul (hProfile r)).congr_deriv
    rw [hFlux]
    ring
  have hProfileCont : Continuous (graetzRadialGreen g) :=
    continuous_iff_continuousAt.mpr fun r => (hProfile r).continuousAt
  have hPair : Continuous (fun r => graetzRadialWeight r * f r * graetzRadialGreen g r) := by
    unfold graetzRadialWeight
    fun_prop
  have hEnergy : Continuous (fun r => r * F r * G r) := (continuous_id.mul hF).mul hG
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun r _ => hProduct r)
    ((hPair.sub hEnergy).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hPair.intervalIntegrable _ _)
    (hEnergy.intervalIntegrable _ _)] at hIntegral
  simp only [graetzRadialGreen, graetzRadialAccumulation, intervalIntegral.integral_same,
    mul_zero, zero_mul, sub_self] at hIntegral
  exact sub_eq_zero.mp hIntegral

/-- A continuous source nonzero in the tube gives strictly positive Green energy. -/
theorem graetz_radial_green_energy_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hNonzero : ∃ r ∈ Ioo (0 : ℝ) 1, f r ≠ 0) :
    0 < ∫ r in (0 : ℝ)..1, graetzRadialWeight r * f r * graetzRadialGreen f r := by
  rw [graetz_radial_green_bilinear_energy f f hf hf]
  let F (r : ℝ) := graetzRadialAccumulation f r / r
  let E (r : ℝ) := r * F r * F r
  have hF : Continuous F := graetz_radial_source_quotient_continuous f hf
  have hE : Continuous E := (continuous_id.mul hF).mul hF
  have hNonzeroAccumulation : ∃ r ∈ Ioo (0 : ℝ) 1, F r ≠ 0 := by
    by_contra! hZero
    obtain ⟨r, hr, hfr⟩ := hNonzero
    have hLoc : graetzRadialAccumulation f =ᶠ[nhds r] (fun _ => 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact (div_eq_zero_iff.mp (hZero s hs)).resolve_right hs.1.ne'
    have hD := (accumulation_hasDerivAt f hf r).congr_of_eventuallyEq hLoc.symm
    have hWeight : 0 < graetzRadialWeight r := by
      have hFactor : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      exact mul_pos hr.1 hFactor
    exact (mul_ne_zero hWeight.ne' hfr) (hD.unique (hasDerivAt_const r (0 : ℝ)))
  obtain ⟨r, hr, hFr⟩ := hNonzeroAccumulation
  change 0 < ∫ s in (0 : ℝ)..1, E s
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] E := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    change 0 ≤ s * F s * F s
    rw [mul_assoc, ← sq]
    exact mul_nonneg hs.1.le (sq_nonneg _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hNonneg (hE.intervalIntegrable 0 1).1]
  have hOpen : IsOpen (Ioo (0 : ℝ) 1 ∩ {s | 0 < E s}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hE)
  have hEr : 0 < E r := by
    change 0 < r * F r * F r
    rw [mul_assoc, ← sq]
    exact mul_pos hr.1 (sq_pos_of_ne_zero hFr)
  refine (hOpen.measure_pos volume ⟨r, hr, hEr⟩).trans_le (measure_mono ?_)
  exact fun s hs => ⟨(show 0 < E s from hs.2).ne', Ioo_subset_Ioc_self hs.1⟩

end Coelestis.ChemicalEngineering
