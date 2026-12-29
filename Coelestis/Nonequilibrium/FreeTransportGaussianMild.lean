import BoltzmannGaussian.PaperAPublicEndpoint
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NE-22 · Inhomogeneous Maxwell molecules and the frozen initial envelope

An initially spatial and velocity Gaussian on ℝ³ × ℝ³ evolves by free transport.
At each position and time its exponent is a linear combination of collision
invariants, so the raw gain exactly balances the raw loss. With Lebesgue velocities,
a finite nonzero angular measure, and the unit Maxwell-molecule kernel, the
collision frequency is positive and bounded. The balance and the variable-rate
integrating factor give an actual cutoff mild solution on every finite lifespan.

At any positive time, use a sufficiently fast particle along x = tv. Even its
attenuated initial contribution exceeds the frozen initial envelope there. The
actual continuous representatives then give a positive-measure strict gap and an
essential-supremum lower bound. The general prepared datum of Paper A is outside
this explicit Gaussian setting.

Catalogue id: NE-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Coelestis.Nonequilibrium

open BoltzmannGaussian

/-- The freely transported spatial and velocity Gaussian on phase space. -/
def freeTransportGaussian (a b t : ℝ) (x v : Velocity3) : ℝ :=
  Real.exp (-a * ‖x - t • v‖ ^ 2 - b * ‖v‖ ^ 2)

/-- A uniform bound on the unit Maxwell-molecule collision frequency. -/
def freeTransportGaussianFrequencyCap (μω : Measure Direction3) (b : ℝ) : ℝ :=
  ∫ p : Velocity3 × Direction3, Real.exp (-b * ‖p.1‖ ^ 2) ∂(volume.prod μω)

open scoped RealInnerProductSpace

private theorem free_gaussian_joint_continuous (a b : ℝ) :
    Continuous (fun q : ℝ × Velocity3 × Velocity3 => freeTransportGaussian a b q.1 q.2.1 q.2.2) := by
  unfold freeTransportGaussian
  fun_prop

private theorem free_gaussian_phase_continuous (a b s : ℝ) :
    Continuous (fun z : Velocity3 × Velocity3 => freeTransportGaussian a b s z.1 z.2) := by
  have hMap : Continuous (fun z : Velocity3 × Velocity3 => (s, z)) :=
    continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using (free_gaussian_joint_continuous a b).comp hMap

private theorem free_gaussian_collision_integrand_continuous (a b t : ℝ) (x : Velocity3) :
    Continuous (fun p : Velocity3 × Direction3 => freeTransportGaussian a b t x p.1) := by
  have hMap : Continuous (fun p : Velocity3 × Direction3 => (t, x, p.1)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_fst)
  simpa only [Function.comp_def] using (free_gaussian_joint_continuous a b).comp hMap

private theorem free_gaussian_collision_parameters_continuous (a b : ℝ) (w : Velocity3) :
    Continuous (fun z : ℝ × Velocity3 => freeTransportGaussian a b z.1 z.2 w) := by
  have hMap : Continuous (fun z : ℝ × Velocity3 => (z.1, z.2, w)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  simpa only [Function.comp_def] using (free_gaussian_joint_continuous a b).comp hMap

private theorem free_gaussian_transport (a b t s : ℝ) (x v : Velocity3) :
    freeTransportGaussian a b s (x - (t - s) • v) v = freeTransportGaussian a b t x v := by
  have h : (x - (t - s) • v) - s • v = x - t • v := by
    rw [sub_sub, ← add_smul, sub_add_cancel]
  simp only [freeTransportGaussian, h]

/-- Momentum and kinetic energy conservation give pointwise detailed balance. -/
theorem free_transport_gaussian_detailed_balance (a b t : ℝ) (x v w : Velocity3)
    (ω : Direction3) :
    freeTransportGaussian a b t x (postVelocity v w ω) *
      freeTransportGaussian a b t x (postPartnerVelocity v w ω) =
      freeTransportGaussian a b t x v * freeTransportGaussian a b t x w := by
  let u := postVelocity v w ω
  let z := postPartnerVelocity v w ω
  have hEnergy : ‖u‖ ^ 2 + ‖z‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := postVelocity_energy v w ω
  have hMomentum : u + z = v + w := postVelocity_add_postPartnerVelocity v w ω
  have hInner : inner ℝ x u + inner ℝ x z = inner ℝ x v + inner ℝ x w := by
    rw [← inner_add_right, ← inner_add_right, hMomentum]
  have hSpatial : ‖x - t • u‖ ^ 2 + ‖x - t • z‖ ^ 2 =
      ‖x - t • v‖ ^ 2 + ‖x - t • w‖ ^ 2 := by
    simp only [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination t ^ 2 * hEnergy - 2 * t * hInner
  change freeTransportGaussian a b t x u * freeTransportGaussian a b t x z = _
  simp only [freeTransportGaussian, ← Real.exp_add]
  congr 1
  linear_combination -a * hSpatial - b * hEnergy

private theorem free_gaussian_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun v : Velocity3 => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := Velocity3) (b := (b : ℂ)) (by simpa using hb) 0 (0 : Velocity3)
  simpa only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.norm_exp_ofReal] using h.norm

private theorem free_gaussian_bound {a : ℝ} (ha : 0 ≤ a) (b t : ℝ) (x w : Velocity3) :
    ‖freeTransportGaussian a b t x w‖ ≤ Real.exp (-b * ‖w‖ ^ 2) := by
  rw [freeTransportGaussian, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ha (sq_nonneg ‖x - t • w‖)])

private theorem free_gaussian_maxwell_frequency (μω : Measure Direction3)
    (a b t : ℝ) (x v : Velocity3) :
    rawNonlinearFrequency volume μω 0 (fun _ => 1) (freeTransportGaussian a b t x) v =
      ∫ p : Velocity3 × Direction3, freeTransportGaussian a b t x p.1 ∂(volume.prod μω) := by
  simp [rawNonlinearFrequency, rawNonlinearFrequencyDensity, collisionRate]

set_option maxHeartbeats 800000 in
/-- The actual cutoff gain and frequency have exact balance, a positive bounded
frequency and a jointly continuous frequency at fixed test velocity. -/
theorem free_transport_gaussian_collision (μω : Measure Direction3) [IsFiniteMeasure μω]
    (hμ : μω ≠ 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ t x v, rawNonlinearGainOperator volume μω 0 (fun _ => 1)
      (freeTransportGaussian a b t x) v =
      freeTransportGaussian a b t x v *
        rawNonlinearFrequency volume μω 0 (fun _ => 1) (freeTransportGaussian a b t x) v) ∧
    (∀ t x v, 0 < rawNonlinearFrequency volume μω 0 (fun _ => 1)
      (freeTransportGaussian a b t x) v ∧
      rawNonlinearFrequency volume μω 0 (fun _ => 1) (freeTransportGaussian a b t x) v ≤
        freeTransportGaussianFrequencyCap μω b) ∧
    (∀ v, Continuous (fun z : ℝ × Velocity3 =>
      rawNonlinearFrequency volume μω 0 (fun _ => 1)
        (freeTransportGaussian a b z.1 z.2) v)) := by
  let μ : Measure (Velocity3 × Direction3) := volume.prod μω
  let F (z : ℝ × Velocity3) (p : Velocity3 × Direction3) := freeTransportGaussian a b z.1 z.2 p.1
  let M (p : Velocity3 × Direction3) := Real.exp (-b * ‖p.1‖ ^ 2)
  have hM : Integrable M μ := (free_gaussian_integrable b hb).comp_fst μω
  have hF (z : ℝ × Velocity3) : Continuous (F z) :=
    free_gaussian_collision_integrand_continuous a b z.1 z.2
  have hParam (p : Velocity3 × Direction3) : Continuous (fun z : ℝ × Velocity3 => F z p) :=
    free_gaussian_collision_parameters_continuous a b p.1
  have hBound (z : ℝ × Velocity3) (p : Velocity3 × Direction3) : ‖F z p‖ ≤ M p :=
    free_gaussian_bound ha.le b z.1 z.2 p.1
  have hFInt (z : ℝ × Velocity3) : Integrable (F z) μ :=
    hM.mono' (hF z).aestronglyMeasurable (Filter.Eventually.of_forall (hBound z))
  have hCont : Continuous (fun z => ∫ p, F z p ∂μ) :=
    continuous_of_dominated (fun z => (hF z).aestronglyMeasurable)
      (fun z => Filter.Eventually.of_forall (hBound z)) hM (Filter.Eventually.of_forall hParam)
  let : NeZero μ := ⟨by
    intro hz
    have hu : μ Set.univ = 0 := by simp [hz]
    dsimp [μ] at hu
    rw [← Set.univ_prod_univ, Measure.prod_prod] at hu
    exact (mul_ne_zero
      (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure Velocity3)))
      (Measure.measure_univ_ne_zero.mpr hμ)) hu⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t x v
    unfold rawNonlinearGainOperator rawNonlinearFrequency
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    simp only [rawNonlinearGainDensity, rawNonlinearFrequencyDensity, collisionRate,
      Real.rpow_zero, one_mul]
    exact free_transport_gaussian_detailed_balance a b t x v p.1 p.2
  · intro t x v
    rw [free_gaussian_maxwell_frequency]
    change 0 < (∫ p, F (t, x) p ∂μ) ∧ (∫ p, F (t, x) p ∂μ) ≤ ∫ p, M p ∂μ
    refine ⟨integral_exp_pos (hFInt (t, x)), integral_mono (hFInt (t, x)) hM ?_⟩
    intro p
    exact le_trans (le_abs_self _) (hBound (t, x) p)
  · intro v
    simp_rw [free_gaussian_maxwell_frequency]
    exact hCont

private theorem variable_rate_gaussian_duhamel (ν : ℝ → ℝ) (hν : Continuous ν)
    (δ t : ℝ) (hδ : 0 < δ) :
    Real.exp (-(∫ s in 0..t, ν s) / δ) +
      (1 / δ) * ∫ s in 0..t, Real.exp (-(∫ r in s..t, ν r) / δ) * ν s = 1 := by
  let A (s : ℝ) := δ * Real.exp (-(∫ r in s..t, ν r) / δ)
  have hDerivative (s : ℝ) :
      HasDerivAt A (Real.exp (-(∫ r in s..t, ν r) / δ) * ν s) s := by
    have hPrimitive := intervalIntegral.integral_hasDerivAt_left
      (hν.intervalIntegrable s t) hν.aestronglyMeasurable.stronglyMeasurableAtFilter hν.continuousAt
    have h := (hPrimitive.neg.div_const δ).exp.const_mul δ
    convert h using 1
    simp
    field_simp [hδ.ne']
  have hContinuousIntegral : Continuous (fun s => ∫ r in s..t, ν r) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (intervalIntegral.integral_hasDerivAt_left (hν.intervalIntegrable s t)
      hν.aestronglyMeasurable.stronglyMeasurableAtFilter hν.continuousAt).continuousAt
  have hIntegrable : IntervalIntegrable (fun s => Real.exp (-(∫ r in s..t, ν r) / δ) * ν s)
      volume 0 t := ((hContinuousIntegral.neg.div_const δ).rexp.mul hν).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDerivative s) hIntegrable]
  simp only [A, intervalIntegral.integral_same, neg_zero, zero_div, Real.exp_zero, mul_one]
  field_simp [hδ.ne']
  <;> ring

private theorem free_gaussian_frequency_along_continuous
    (μω : Measure Direction3) [IsFiniteMeasure μω] (hμ : μω ≠ 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) (x v : Velocity3) :
    Continuous (fun s => cutoffBoltzmannCharacteristicFrequency volume μω 0 (fun _ => 1)
      (fun r y w => y - r • w) (freeTransportGaussian a b) t s x v) := by
  unfold cutoffBoltzmannCharacteristicFrequency
  have h := (free_transport_gaussian_collision μω hμ a b ha hb).2.2 v
  have hMap : Continuous (fun s : ℝ => (s, x - (t - s) • v)) := by fun_prop
  simpa only [Function.comp_def] using h.comp hMap

set_option maxHeartbeats 800000 in
/-- Construct an actual inhomogeneous cutoff mild solution along free transport. -/
theorem free_transport_gaussian_mild_solution (μω : Measure Direction3) [IsFiniteMeasure μω]
    (hμ : μω ≠ 0) (a b δ T : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hT : 0 < T) :
    ∃ H : CutoffBoltzmannMildSolution Velocity3 volume μω 0 (fun _ => 1),
      H.delta = δ ∧ H.lifespan = T ∧ H.backward = (fun t x v => x - t • v) ∧
      H.initial = freeTransportGaussian a b 0 ∧ H.solution = freeTransportGaussian a b := by
  let backward (t : ℝ) (x v : Velocity3) := x - t • v
  let F := freeTransportGaussian a b
  let H : CutoffBoltzmannMildSolution Velocity3 volume μω 0 (fun _ => 1) :=
    { delta := δ
      lifespan := T
      backward := backward
      initial := F 0
      solution := F
      delta_pos := hδ
      lifespan_nonneg := hT.le
      rate_nonneg := by intros; simp [collisionRate]
      solution_nonneg := by intros; exact (Real.exp_pos _).le
      mild_identity := by
        intro t _ x v
        let ν (s : ℝ) := cutoffBoltzmannCharacteristicFrequency volume μω 0 (fun _ => 1)
          backward F t s x v
        have hν : Continuous ν := free_gaussian_frequency_along_continuous μω hμ a b ha hb t x v
        have hInit : F 0 (backward t x v) v = F t x v := by
          simpa [backward] using free_gaussian_transport a b t 0 x v
        have hGain (s : ℝ) : cutoffBoltzmannCharacteristicGain volume μω 0 (fun _ => 1)
            backward F t s x v = F t x v * ν s := by
          unfold cutoffBoltzmannCharacteristicGain
          rw [(free_transport_gaussian_collision μω hμ a b ha hb).1]
          exact congrArg (fun y : ℝ => y * ν s) (free_gaussian_transport a b t s x v)
        have hGainIntegral :
            (∫ s in 0..t, Real.exp (-(∫ r in s..t, ν r) / δ) * (F t x v * ν s)) =
            F t x v * ∫ s in 0..t, Real.exp (-(∫ r in s..t, ν r) / δ) * ν s := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro s _
          ring
        unfold cutoffBoltzmannGainContribution
        change F t x v = F 0 (backward t x v) v * Real.exp (-(∫ s in 0..t, ν s) / δ) +
          (1 / δ) * ∫ s in 0..t, Real.exp (-(∫ r in s..t, ν r) / δ) *
            cutoffBoltzmannCharacteristicGain volume μω 0 (fun _ => 1) backward F t s x v
        simp_rw [hInit, hGain, hGainIntegral]
        linear_combination (-F t x v) * variable_rate_gaussian_duhamel ν hν δ t hδ }
  exact ⟨H, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- At positive times the retained-initial contribution alone defeats the frozen
initial envelope on a positive-measure neighborhood for an explicit Gaussian solution. -/
theorem free_transport_gaussian_frozen_envelope_obstruction
    (μω : Measure Direction3) [IsFiniteMeasure μω] (hμ : μω ≠ 0)
    (a b δ T t : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (ht : 0 < t) (htT : t ≤ T) :
    ∃ H : CutoffBoltzmannMildSolution Velocity3 volume μω 0 (fun _ => 1),
      H.delta = δ ∧ H.lifespan = T ∧ H.backward = (fun s x v => x - s • v) ∧
      H.initial = freeTransportGaussian a b 0 ∧ H.solution = freeTransportGaussian a b ∧
      ∃ v : Velocity3,
        let x := t • v
        let μ : Measure (Velocity3 × Velocity3) := volume.prod volume
        H.initial x v <
          H.initial (H.backward t x v) v *
            Real.exp (-(∫ s in 0..t,
              cutoffBoltzmannCharacteristicFrequency volume μω 0 (fun _ => 1)
                H.backward H.solution t s x v) / H.delta) ∧
        (¬ ∀ᵐ z ∂μ, H.solution t z.1 z.2 ≤ H.initial z.1 z.2) ∧
        ∃ r : ℝ, 0 < r ∧ μ (Metric.ball (x, v) r) ≠ 0 ∧
          (∀ z ∈ Metric.ball (x, v) r, (H.solution t x v - H.initial x v) / 2 <
            H.solution t z.1 z.2 - H.initial z.1 z.2) ∧
          ENNReal.ofReal ((H.solution t x v - H.initial x v) / 2) ≤
            eLpNorm (fun z : Velocity3 × Velocity3 => H.solution t z.1 z.2 - H.initial z.1 z.2) ∞ μ := by
  obtain ⟨H, hDelta, hLife, hBackward, hInitial, hSolution⟩ :=
    free_transport_gaussian_mild_solution μω hμ a b δ T ha hb hδ (ht.trans_le htT)
  let B := freeTransportGaussianFrequencyCap μω b
  have hCollision := free_transport_gaussian_collision μω hμ a b ha hb
  have hB : 0 < B := (hCollision.2.1 0 0 0).1.trans_le (hCollision.2.1 0 0 0).2
  let R := Real.sqrt ((t * B / δ + 1) / (a * t ^ 2))
  let e : Velocity3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let v : Velocity3 := R • e
  let x := t • v
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hR : 0 < R := by dsimp [R]; positivity
  have hv : ‖v‖ = R := by
    change ‖R • e‖ = R
    rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hc : a * t ^ 2 * ‖v‖ ^ 2 = t * B / δ + 1 := by
    rw [hv]
    dsimp only [R]
    rw [Real.sq_sqrt (by positivity : 0 ≤ (t * B / δ + 1) / (a * t ^ 2))]
    field_simp [ha.ne', ht.ne']
  let ν (s : ℝ) := cutoffBoltzmannCharacteristicFrequency volume μω 0 (fun _ => 1)
    H.backward H.solution t s x v
  have hνEq (s : ℝ) : ν s = rawNonlinearFrequency volume μω 0 (fun _ => 1)
      (freeTransportGaussian a b s (x - (t - s) • v)) v := by
    simp only [ν, cutoffBoltzmannCharacteristicFrequency, hBackward, hSolution]
  have hν : Continuous ν := by
    simpa only [ν, hBackward, hSolution] using
      free_gaussian_frequency_along_continuous μω hμ a b ha hb t x v
  have hLoss : (∫ s in 0..t, ν s) ≤ t * B := by
    calc
      (∫ s in 0..t, ν s) ≤ ∫ _ in 0..t, B :=
        intervalIntegral.integral_mono_on ht.le (hν.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun s _ => by
            rw [hνEq]
            exact (hCollision.2.1 s (x - (t - s) • v) v).2)
      _ = t * B := by simp
  have hLossDiv := div_le_div_of_nonneg_right hLoss hδ.le
  have hInitialValue : H.initial x v = Real.exp (-a * (t ^ 2 * ‖v‖ ^ 2) - b * ‖v‖ ^ 2) := by
    rw [hInitial, freeTransportGaussian]
    simp [x, norm_smul, Real.norm_eq_abs, mul_pow]
  have hRetained : H.initial (H.backward t x v) v = Real.exp (-b * ‖v‖ ^ 2) := by
    simp [hInitial, hBackward, freeTransportGaussian, x]
  have hStrict : H.initial x v < H.initial (H.backward t x v) v *
      Real.exp (-(∫ s in 0..t, ν s) / H.delta) := by
    rw [hInitialValue, hRetained, hDelta, ← Real.exp_add, Real.exp_lt_exp, neg_div]
    nlinarith only [hc, hLossDiv]
  have hTime : t ∈ Set.Icc (0 : ℝ) H.lifespan := ⟨ht.le, by simpa only [hLife] using htT⟩
  have hPoint : H.initial x v < H.solution t x v := by
    exact hStrict.trans_le (H.toRepresentative.lower hTime x v)
  have hF : Continuous (fun z : Velocity3 × Velocity3 => H.solution t z.1 z.2) := by
    rw [hSolution]
    exact free_gaussian_phase_continuous a b t
  have hG : Continuous (fun z : Velocity3 × Velocity3 => H.initial z.1 z.2) := by
    rw [hInitial]
    exact free_gaussian_phase_continuous a b 0
  let μ : Measure (Velocity3 × Velocity3) := volume.prod volume
  exact ⟨H, hDelta, hLife, hBackward, hInitial, hSolution, v, hStrict,
    not_ae_le_of_continuous_strictGap μ hF hG (x0 := (x, v)) hPoint,
    exists_positiveMeasureBall_and_eLpNorm_top_lower_of_continuous_strictGap
      μ hF hG (x0 := (x, v)) hPoint⟩

end Coelestis.Nonequilibrium
