import Coelestis.MaterialsResponse.SpinWave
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

private lemma brillouinZone_measurable (a : ℝ) : MeasurableSet (spinWaveBrillouinZone a) := by
  change MeasurableSet {k : K₃ | ∀ i : Fin 3, |a * k i| ≤ Real.pi}
  rw [show {k : K₃ | ∀ i : Fin 3, |a * k i| ≤ Real.pi} =
      ⋂ i : Fin 3, {k : K₃ | |a * k i| ≤ Real.pi} by ext k; simp]
  exact MeasurableSet.iInter fun i => measurableSet_le
    ((continuous_const.mul (EuclideanSpace.proj i).continuous).abs.measurable) measurable_const

private lemma magnonEnergy_continuous (J S a : ℝ) :
    Continuous (magnonEnergy J S a : K₃ → ℝ) := by
  rw [show (magnonEnergy J S a : K₃ → ℝ) =
      (fun k : K₃ => 2 * J * S * ∑ i, (1 - Real.cos (a * k i))) from
        funext (magnonEnergy_eq J S a)]
  apply continuous_const.mul
  refine continuous_finsetSum Finset.univ
    (f := fun (i : Fin 3) (k : K₃) => 1 - Real.cos (a * k i)) fun i _ => ?_
  have hcoord : Continuous (fun k : K₃ => k i) := (EuclideanSpace.proj i).continuous
  exact continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul hcoord))

private lemma boseOccupation_measurable (J S a T : ℝ) :
    Measurable (spinWaveBoseOccupation J S a T) := by
  unfold spinWaveBoseOccupation
  exact measurable_const.div
    ((Real.continuous_exp.measurable.comp
      ((magnonEnergy_continuous J S a).measurable.div_const T)).sub_const 1)

private lemma bose_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 1 / (Real.exp y - 1) :=
  div_nonneg zero_le_one (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hy))

private lemma bose_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    1 / (Real.exp y - 1) ≤ 1 / (Real.exp x - 1) :=
  one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
    (sub_le_sub_right (Real.exp_le_exp.mpr hxy) 1)

private lemma quadratic_bose_nonneg (D T : ℝ) (hD : 0 < D) (hT : 0 < T) (k : K₃) :
    0 ≤ blochIntegrand D T k := bose_nonneg (by positivity)

private lemma quadratic_bose_integrable (D T : ℝ) (hD : 0 < D) (hT : 0 < T) :
    Integrable (blochIntegrand D T) := by
  have hmeas : Measurable (blochIntegrand D T) := by
    unfold blochIntegrand
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (quadratic_bose_nonneg D T hD hT)),
    lintegral_bloch_scaling hD hT]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_blochIntegrand_lt_top

private lemma magnonEnergy_lower_on_zone (J S a : ℝ) (hJ : 0 < J) (hS : 0 < S)
    (k : K₃) (hk : k ∈ spinWaveBrillouinZone a) :
    4 / Real.pi ^ 2 * (J * S * a ^ 2) * ‖k‖ ^ 2 ≤ magnonEnergy J S a k := by
  rw [magnonEnergy_eq, EuclideanSpace.real_norm_sq_eq]
  calc
    _ = 2 * J * S * (∑ i : Fin 3, (2 / Real.pi ^ 2) * (a * k i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      linarith only [Real.cos_le_one_sub_mul_cos_sq (hk i)]

private lemma lattice_bose_nonneg (J S a T : ℝ) (hJ : 0 < J) (hS : 0 < S)
    (hT : 0 < T) (k : K₃) : 0 ≤ spinWaveBoseOccupation J S a T k :=
  bose_nonneg (div_nonneg (magnonEnergy_nonneg hJ.le hS.le a k) hT.le)

private lemma lattice_bose_le_quadratic (J S a T : ℝ) (hJ : 0 < J) (hS : 0 < S)
    (ha : 0 < a) (hT : 0 < T) (k : K₃) (hk : k ∈ spinWaveBrillouinZone a) :
    spinWaveBoseOccupation J S a T k ≤
      blochIntegrand (4 / Real.pi ^ 2 * (J * S * a ^ 2)) T k := by
  rcases eq_or_ne k 0 with rfl | hne
  · simp [spinWaveBoseOccupation, blochIntegrand, magnonEnergy_eq]
  · have hp : 0 < ‖k‖ := norm_pos_iff.mpr hne
    exact bose_antitone (by positivity)
      (div_le_div_of_nonneg_right (magnonEnergy_lower_on_zone J S a hJ hS k hk) hT.le)

/-- At any positive thermal energy, the magnon occupation is integrable on
the first Brillouin zone. -/
theorem spin_wave_brillouin_occupation_integrable (J S a T : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) (hT : 0 < T) :
    IntegrableOn (spinWaveBoseOccupation J S a T) (spinWaveBrillouinZone a) := by
  have hdom : IntegrableOn (blochIntegrand (4 / Real.pi ^ 2 * (J * S * a ^ 2)) T)
      (spinWaveBrillouinZone a) :=
    (quadratic_bose_integrable _ _ (by positivity) hT).integrableOn
  refine hdom.mono_nonneg (boseOccupation_measurable J S a T).aestronglyMeasurable ?_ ?_
  · exact ae_of_all _ (lattice_bose_nonneg J S a T hJ hS hT)
  · exact ae_restrict_of_forall_mem (brillouinZone_measurable a)
      (lattice_bose_le_quadratic J S a T hJ hS ha hT)

private lemma brillouinZone_contains_ball (a : ℝ) (ha : 0 < a) :
    Metric.ball (0 : K₃) (Real.pi / a) ⊆ spinWaveBrillouinZone a := by
  intro k hk i
  have hnorm : ‖k‖ < Real.pi / a := by
    simpa only [Metric.mem_ball, dist_zero_right] using hk
  have hcoord : |k i| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le k i)
  rw [abs_mul, abs_of_pos ha, mul_comm]
  exact (le_div_iff₀ ha).mp (hcoord.trans hnorm.le)

private lemma sqrt_pow_three {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ 3 = x ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

set_option maxHeartbeats 500000 in
/-- The original cosine dispersion yields the Bloch low-temperature coefficient
when integrated over the first Brillouin zone. -/
theorem spin_wave_brillouin_bloch_limit (J S a : ℝ)
    (hJ : 0 < J) (hS : 0 < S) (ha : 0 < a) :
    Tendsto (fun T => spinWaveBrillouinDensity J S a T / (T / (J * S * a ^ 2)) ^ ((3 : ℝ) / 2))
      (𝓝[>] 0) (𝓝 ((riemannZeta (3 / 2)).re * (1 / (4 * Real.pi)) ^ ((3 : ℝ) / 2))) := by
  let D : ℝ := J * S * a ^ 2
  let c : ℝ := 4 / Real.pi ^ 2
  let s (T : ℝ) := Real.sqrt (T / D)
  let f (T : ℝ) (q : K₃) := (spinWaveBrillouinZone a).indicator
    (spinWaveBoseOccupation J S a T) (s T • q)
  have hD : 0 < D := by positivity
  have hc : 0 < c := by positivity
  have hs (T : ℝ) (hT : 0 < T) : 0 < s T := Real.sqrt_pos.2 (div_pos hT hD)
  have hs2 (T : ℝ) (hT : 0 < T) : s T ^ 2 = T / D :=
    Real.sq_sqrt (div_nonneg hT.le hD.le)
  have hs3 (T : ℝ) (hT : 0 < T) : s T ^ 3 = (T / D) ^ ((3 : ℝ) / 2) :=
    sqrt_pow_three (div_nonneg hT.le hD.le)
  have hscaledBose (T : ℝ) (hT : 0 < T) (q : K₃) :
      blochIntegrand (c * D) T (s T • q) = blochIntegrand c 1 q := by
    unfold blochIntegrand
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs T hT), mul_pow, hs2 T hT, div_one]
    congr 3
    field_simp
  have hdom (T : ℝ) (hT : 0 < T) (q : K₃) : ‖f T q‖ ≤ blochIntegrand c 1 q := by
    by_cases hz : s T • q ∈ spinWaveBrillouinZone a
    · rw [show f T q = spinWaveBoseOccupation J S a T (s T • q) from indicator_of_mem hz _,
        Real.norm_of_nonneg (lattice_bose_nonneg J S a T hJ hS hT _)]
      exact (lattice_bose_le_quadratic J S a T hJ hS ha hT _ hz).trans_eq (hscaledBose T hT q)
    · rw [show f T q = 0 from indicator_of_notMem hz _, norm_zero]
      exact quadratic_bose_nonneg c 1 hc one_pos q
  have hq_lim (q : K₃) (hq : q ≠ 0) :
      Tendsto (fun T => f T q) (𝓝[>] 0) (𝓝 (blochIntegrand 1 1 q)) := by
    have hsmul : Continuous (fun T => s T • q) :=
      (Real.continuous_sqrt.comp (continuous_id.div_const D)).smul continuous_const
    have h0 : Tendsto (fun T => s T • q) (𝓝[>] 0) (𝓝 (0 : K₃)) := by
      simpa [s] using (hsmul.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpunctured : Tendsto (fun T => s T • q) (𝓝[>] 0) (𝓝[≠] (0 : K₃)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      exact smul_ne_zero (hs T hT).ne' hq
    have hratio := ((tendsto_magnonEnergy_div_norm_sq J S ha).comp hpunctured).mul_const
      (‖q‖ ^ 2 / D)
    have hratio' : Tendsto (fun T => magnonEnergy J S a (s T • q) / T)
        (𝓝[>] 0) (𝓝 (‖q‖ ^ 2)) := by
      have hcancel : D * (‖q‖ ^ 2 / D) = ‖q‖ ^ 2 := by field_simp
      rw [hcancel] at hratio
      refine hratio.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      change magnonEnergy J S a (s T • q) / ‖s T • q‖ ^ 2 * (‖q‖ ^ 2 / D) = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs T hT), mul_pow, hs2 T hT]
      have hnorm : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
      field_simp
    have hexp := (Real.continuous_exp.tendsto (‖q‖ ^ 2)).comp hratio'
    have hden : Real.exp (‖q‖ ^ 2) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity [norm_pos_iff.mpr hq]))).ne'
    have hbose := (tendsto_const_nhds (x := (1 : ℝ))).div (hexp.sub_const 1) hden
    have hmem : ∀ᶠ T : ℝ in 𝓝[>] 0, s T • q ∈ spinWaveBrillouinZone a :=
      h0.eventually (mem_of_superset (Metric.ball_mem_nhds 0 (div_pos Real.pi_pos ha))
        (brillouinZone_contains_ball a ha))
    have hbl : blochIntegrand 1 1 q = 1 / (Real.exp (‖q‖ ^ 2) - 1) := by
      simp [blochIntegrand]
    rw [hbl]
    refine hbose.congr' ?_
    filter_upwards [hmem] with T hT
    exact (indicator_of_mem hT (spinWaveBoseOccupation J S a T)).symm
  have hlim : Tendsto (fun T => ∫ q : K₃, f T q) (𝓝[>] 0)
      (𝓝 (∫ q : K₃, blochIntegrand 1 1 q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (blochIntegrand c 1)
    · refine Eventually.of_forall fun T => ?_
      have hscale : Continuous (fun q : K₃ => s T • q) := Continuous.const_smul continuous_id (s T)
      exact (((boseOccupation_measurable J S a T).indicator (brillouinZone_measurable a)).comp
        hscale.measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      exact ae_of_all _ (hdom T hT)
    · exact quadratic_bose_integrable c 1 hc one_pos
    · have hql : ∀ᵐ q : K₃ ∂volume, q ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hql] with q hq
      exact hq_lim q hq
  have hcoeff := hlim.const_mul (1 / (2 * Real.pi) ^ 3)
  rw [bloch_magnonDensity_zeta (D := 1) (kT := 1) one_pos one_pos] at hcoeff
  simp only [mul_one] at hcoeff
  refine hcoeff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  have hsubst := Measure.integral_comp_smul_of_nonneg (volume : Measure K₃)
    ((spinWaveBrillouinZone a).indicator (spinWaveBoseOccupation J S a T)) (s T)
    (hR := (hs T hT).le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, hs3 T hT,
    integral_indicator (brillouinZone_measurable a)] at hsubst
  change (1 / (2 * Real.pi) ^ 3) * (∫ q : K₃, f T q) =
    spinWaveBrillouinDensity J S a T / (T / D) ^ ((3 : ℝ) / 2)
  rw [show (∫ q : K₃, f T q) = _ from hsubst, spinWaveBrillouinDensity]
  ring

end Coelestis.MaterialsResponse
