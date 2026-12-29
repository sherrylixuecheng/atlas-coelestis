import Coelestis.SoftMatter.TubeRandomHoldingClock
import Coelestis.SoftMatter.TubeRenewalFiniteMean

/-!
# PS-87 · Independent midpoint resets of the random holding-time tube clock

Every renewal starts at the midpoint of the same absorbing tube shape and
uses a fresh fair-coin path and a fresh sequence of nonnegative holding times.
Their independent product gives the actual IID escape durations. The mean
duration is derived from the one-hop mean and the midpoint first-exit formula.
A separate independent product of centered coil steps gives a net displacement
on the joint space. The finite-mean renewal theorem gives its long-time
coordinate mean-square rate. Under the stated Rouse one-hop mean and coil
second moment, the midpoint time scales cubically and the diffusivity scales
as an inverse square. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Function ProbabilityTheory Topology

namespace Coelestis.SoftMatter

/-- One reset is a fresh coin path and a fresh path of holding times. -/
abbrev TubeResetState := (ℕ → Bool) × (ℕ → ℝ≥0∞)

/-- The complete sequence of independently reset tube runs. -/
noncomputable def tubeResetMeasure (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    Measure (ℕ → TubeResetState) :=
  Measure.infinitePi (fun _ : ℕ => tubeCoinClockMeasure ν)

/-- The real exit duration of the nth run of the tube with midpoint `N`. -/
noncomputable def tubeMidpointResetWait (N k : ℕ) (runs : ℕ → TubeResetState) : ℝ :=
  (tubeCoinPhysicalExit (2 * N) N (runs k)).toReal

/-- Independent coil increments with the given coordinate step law. -/
noncomputable def tubeResetStepMeasure (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => ρ)

/-- The net coordinate displacement after all renewals completed by time `t`. -/
def tubeResetDisplacement (P : ℝ → (ℕ → TubeResetState) → ℕ) (t : ℝ)
    (state : (ℕ → TubeResetState) × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range (P t state.1), state.2 i

local instance tubeClockProbability (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (tubeCoinClockMeasure ν) := by
  unfold tubeCoinClockMeasure tubeCoinPathMeasure
  infer_instance

local instance tubeResetProbability (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (tubeResetMeasure ν) := by
  unfold tubeResetMeasure
  infer_instance

local instance tubeResetStepProbability (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (tubeResetStepMeasure ρ) := by
  unfold tubeResetStepMeasure
  infer_instance

private theorem physicalExit_measurable_for_reset (m i : ℕ) :
    Measurable (tubeCoinPhysicalExit m i) := by
  apply Measurable.iSup
  intro n
  let cap (path : ℕ → Bool) := tubeCoinCappedExit m i (fun j : Fin n => path j.val)
  have hCap : Measurable cap :=
    (measurable_of_countable _).comp (measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val))
  have hSum : Measurable (fun z : ℕ × (ℕ → ℝ≥0∞) => ∑ k ∈ Finset.range z.1, z.2 k) :=
    measurable_from_prod_countable_right fun k =>
      Finset.measurable_fun_sum (Finset.range k) (fun j _ => measurable_pi_apply j)
  exact hSum.comp ((hCap.comp measurable_fst).prodMk measurable_snd)

private theorem integral_infinitePi_coordinate {S : Type*} [MeasurableSpace S]
    (law : Measure S) [IsProbabilityMeasure law] (f : S → ℝ) (hf : Measurable f) (k : ℕ) :
    (∫ ω : ℕ → S, f (ω k) ∂Measure.infinitePi (fun _ : ℕ => law)) = ∫ x, f x ∂law := by
  have hEval := Measure.infinitePi_map_eval (fun _ : ℕ => law) k
  have hMeas : AEStronglyMeasurable f
      ((Measure.infinitePi (fun _ : ℕ => law)).map (fun ω : ℕ → S => ω k)) := by
    rw [hEval]
    exact hf.aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply k).aemeasurable hMeas, hEval]

/-- The actual reset clock has measurable IID durations, simultaneously finite almost surely,
and its mean is the one-hop mean times the squared midpoint index. -/
theorem tube_midpoint_reset_waits_iid (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hFinite : (∫⁻ s, s ∂ν) ≠ ∞) (N : ℕ) (hN : 0 < N) :
    let μ := tubeResetMeasure ν
    let D := tubeMidpointResetWait N
    (∀ k, Measurable (D k)) ∧ iIndepFun D μ ∧
      (∀ k, IdentDistrib (D k) (D 0) μ μ) ∧
      (∀ᵐ runs ∂μ, ∀ k, tubeCoinPhysicalExit (2 * N) N (runs k) < ∞) ∧
      (∀ k, Integrable (D k) μ ∧ (∫ runs, D k runs ∂μ) =
        (N : ℝ) ^ 2 * (∫⁻ s, s ∂ν).toReal) := by
  let f (state : TubeResetState) := (tubeCoinPhysicalExit (2 * N) N state).toReal
  have hf : Measurable f := ENNReal.measurable_toReal.comp (physicalExit_measurable_for_reset _ _)
  have hD (k : ℕ) : Measurable (tubeMidpointResetWait N k) := hf.comp (measurable_pi_apply k)
  have hEval (k : ℕ) : MeasurePreserving (Function.eval k) (tubeResetMeasure ν)
      (tubeCoinClockMeasure ν) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => tubeCoinClockMeasure ν) k
  obtain ⟨hFiniteAE, hInt, hMean⟩ := tube_coin_physical_exit_integral ν hFinite (2 * N) N
    (by omega) (by omega)
  refine ⟨hD, iIndepFun_infinitePi (X := fun _ : ℕ => f) (fun _ => hf), ?_, ?_, ?_⟩
  · intro k
    have h : IdentDistrib (Function.eval k : (ℕ → TubeResetState) → TubeResetState)
        (Function.eval 0) (tubeResetMeasure ν) (tubeResetMeasure ν) :=
      ⟨(hEval k).measurable.aemeasurable, (hEval 0).measurable.aemeasurable,
        (hEval k).map_eq.trans (hEval 0).map_eq.symm⟩
    exact h.comp hf
  · rw [ae_all_iff]
    exact fun k => (hEval k).quasiMeasurePreserving.ae hFiniteAE
  · intro k
    refine ⟨(hEval k).integrable_comp_of_integrable hInt, ?_⟩
    change (∫ runs : ℕ → TubeResetState, f (runs k) ∂tubeResetMeasure ν) = _
    calc
      _ = ∫ state, f state ∂tubeCoinClockMeasure ν :=
        integral_infinitePi_coordinate (tubeCoinClockMeasure ν) f hf k
      _ = _ := by
        change (∫ state, f state ∂tubeCoinClockMeasure ν) = _ at hMean
        rw [hMean]
        push_cast
        ring

private theorem tubeReset_product_msd (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (P : ℝ → (ℕ → TubeResetState) → ℕ) (t v : ℝ)
    (hP : Measurable (P t)) (hCount : Integrable (fun runs => (P t runs : ℝ)) (tubeResetMeasure ν))
    (hU : ∀ i, MemLp (fun steps : ℕ → ℝ => steps i) 2 (tubeResetStepMeasure ρ))
    (hUi : iIndepFun (fun i (steps : ℕ → ℝ) => steps i) (tubeResetStepMeasure ρ))
    (hUMean : ∀ i, (∫ steps : ℕ → ℝ, steps i ∂tubeResetStepMeasure ρ) = 0)
    (hUVar : ∀ i, (∫ steps : ℕ → ℝ, (steps i) ^ 2 ∂tubeResetStepMeasure ρ) = v) :
    Integrable (fun state => tubeResetDisplacement P t state ^ 2)
      ((tubeResetMeasure ν).prod (tubeResetStepMeasure ρ)) ∧
      (∫ state, tubeResetDisplacement P t state ^ 2 ∂((tubeResetMeasure ν).prod (tubeResetStepMeasure ρ))) =
        tubeNetMSD (tubeResetMeasure ν) (tubeResetStepMeasure ρ) P (fun i steps => steps i) t := by
  let U (i : ℕ) (steps : ℕ → ℝ) := steps i
  let Q := tubeResetStepMeasure ρ
  have hDisp : Measurable (tubeResetDisplacement P t) := by
    have hSum : Measurable (fun z : ℕ × (ℕ → ℝ) => ∑ i ∈ Finset.range z.1, z.2 i) :=
      measurable_from_prod_countable_right fun n =>
        Finset.measurable_fun_sum (Finset.range n) (fun i _ => measurable_pi_apply i)
    exact hSum.comp ((hP.comp measurable_fst).prodMk measurable_snd)
  have hInner (runs : ℕ → TubeResetState) :
      Integrable (fun steps => tubeResetDisplacement P t (runs, steps) ^ 2) Q :=
    (memLp_finsetSum (Finset.range (P t runs)) (fun i _ => hU i)).integrable_sq
  have hInnerEq (runs : ℕ → TubeResetState) :
      (∫ steps, ‖tubeResetDisplacement P t (runs, steps) ^ 2‖ ∂Q) = (P t runs : ℝ) * v := by
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact tube_step_sum_sq U v hU (fun _ _ h => hUi.indepFun h) hUMean hUVar (P t runs)
  have hIntegrable : Integrable (fun state => tubeResetDisplacement P t state ^ 2)
      ((tubeResetMeasure ν).prod Q) :=
    (integrable_prod_iff (hDisp.pow_const 2).aestronglyMeasurable).2
      ⟨.of_forall hInner, (hCount.mul_const v).congr (.of_forall fun runs => (hInnerEq runs).symm)⟩
  refine ⟨hIntegrable, ?_⟩
  rw [integral_prod _ hIntegrable]
  rfl

/-- Independent resets from the actual midpoint clock give a cubic mean escape time and
inverse-square coordinate diffusivity. The displacement is the actual stopped net sum
on the product of the independent clock and increment laws. -/
theorem tube_midpoint_reset_diffusion (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (N : ℕ) (hN : 0 < N) (a b ζ θ : ℝ)
    (ha : 0 < a) (hζ : 0 < ζ) (hθ : 0 < θ) (hFinite : (∫⁻ s, s ∂ν) ≠ ∞)
    (hScale : (∫⁻ s, s ∂ν).toReal = a ^ 2 * ζ * (N : ℝ) / (2 * θ))
    (hSteps : MemLp (id : ℝ → ℝ) 2 ρ) (hCenter : (∫ x, x ∂ρ) = 0)
    (hSecond : (∫ x, x ^ 2 ∂ρ) = (N : ℝ) * b ^ 2 / 3) :
    let μ := tubeResetMeasure ν
    let Q := tubeResetStepMeasure ρ
    let D := tubeMidpointResetWait N
    (∫ runs, D 0 runs ∂μ) = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 ∧
      ∃ P : ℝ → (ℕ → TubeResetState) → ℕ, (∀ t, Measurable (P t)) ∧
        (∀ᵐ runs ∂μ, ∀ t : ℝ, 0 ≤ t →
          tubeRenewalEpoch D (P t runs) runs ≤ t ∧ t < tubeRenewalEpoch D (P t runs + 1) runs) ∧
        (∀ t : ℝ, 0 ≤ t → Integrable (fun state => tubeResetDisplacement P t state ^ 2) (μ.prod Q)) ∧
        Tendsto (fun t : ℝ => (∫ runs, (P t runs : ℝ) ∂μ) / t) atTop
          (𝓝 (1 / ((a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3))) ∧
        Tendsto (fun t : ℝ => (∫ state, tubeResetDisplacement P t state ^ 2 ∂μ.prod Q) / (2 * t))
          atTop (𝓝 ((θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2)) := by
  let μ := tubeResetMeasure ν
  let Q := tubeResetStepMeasure ρ
  let D := tubeMidpointResetWait N
  let v := (N : ℝ) * b ^ 2 / 3
  obtain ⟨hDm, hDi, hDid, _, hMom⟩ := tube_midpoint_reset_waits_iid ν hFinite N hN
  obtain ⟨hD, hMeanExit⟩ := hMom 0
  have hCubic : (∫ runs, D 0 runs ∂μ) = (a ^ 2 * ζ / (2 * θ)) * (N : ℝ) ^ 3 := by
    change (∫ runs, tubeMidpointResetWait N 0 runs ∂tubeResetMeasure ν) = _
    rw [hMeanExit, hScale]
    ring
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hPos : 0 < ∫ runs, D 0 runs ∂μ := by rw [hCubic]; positivity
  have hDNonneg : ∀ᵐ runs ∂μ, ∀ i, 0 ≤ D i runs :=
    .of_forall fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨P, hP, hClock⟩ := exists_tube_renewal_count_finite_mean D hDm hDi hDid hD hPos hDNonneg
  obtain ⟨hCount, hRate⟩ := tube_mean_renewal_count_finite_mean D P hDm hDi hDid hD hPos hP hClock
  let U (i : ℕ) (steps : ℕ → ℝ) := steps i
  have hUi : iIndepFun U Q := iIndepFun_infinitePi (X := fun _ : ℕ => (id : ℝ → ℝ))
    (fun _ => measurable_id)
  have hU (i : ℕ) : MemLp (U i) 2 Q :=
    hSteps.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) i)
  have hUMean (i : ℕ) : (∫ steps, U i steps ∂Q) = 0 :=
    (integral_infinitePi_coordinate ρ id measurable_id i).trans hCenter
  have hUVar (i : ℕ) : (∫ steps, (U i steps) ^ 2 ∂Q) = v :=
    (integral_infinitePi_coordinate ρ (fun x => x ^ 2) (measurable_id.pow_const 2) i).trans hSecond
  have hMSD (t : ℝ) (ht : 0 ≤ t) := tubeReset_product_msd ν ρ P t v (hP t) (hCount t ht)
    hU hUi hUMean hUVar
  refine ⟨hCubic, P, hP, hClock.mono (fun _ hω => hω.2),
    fun t ht => (hMSD t ht).1, ?_, ?_⟩
  · rwa [hCubic] at hRate
  · have h := tube_net_diffusivity_finite_mean D P U v hDm hDi hDid hD hPos hP hClock hU
        (fun _ _ hij => hUi.indepFun hij) hUMean hUVar
    have hValue : v / (2 * ∫ runs, D 0 runs ∂μ) = (θ * b ^ 2 / (3 * a ^ 2 * ζ)) / (N : ℝ) ^ 2 := by
      rw [hCubic]
      dsimp only [v]
      field_simp [ha.ne', hζ.ne', hθ.ne', hNreal.ne']
    rw [hValue] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(hMSD t ht).2]

end Coelestis.SoftMatter
