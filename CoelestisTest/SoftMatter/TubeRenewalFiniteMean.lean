import Coelestis.SoftMatter.TubeRenewalFiniteMean
import Coelestis.SoftMatter.TubeCoinPathExit

/-! Independent fair waits of length 0 or 1 have mean 1/2. Thus the mean
completed renewal rate is 2 and the diffusivity for centered unit-variance
steps on a separate fair-coin space is 1. -/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Topology ProbabilityTheory

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private noncomputable abbrev fair : Measure Bool :=
  bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ))

local instance : IsProbabilityMeasure tubeCoinPathMeasure := by
  unfold tubeCoinPathMeasure
  infer_instance

private def wait (b : Bool) : ℝ := if b then 1 else 0
private def step (b : Bool) : ℝ := if b then 1 else -1
private def waits (i : ℕ) (ω : ℕ → Bool) := wait (ω i)
private def steps (i : ℕ) (ω : ℕ → Bool) := step (ω i)

private theorem integral_coord (g : Bool → ℝ) (i : ℕ) :
    (∫ ω, g (ω i) ∂tubeCoinPathMeasure) = (g true + g false) / 2 := by
  have hMap := integral_map (μ := tubeCoinPathMeasure) (φ := fun ω : ℕ → Bool => ω i)
    (measurable_pi_apply i).aemeasurable (f := g) Measurable.of_discrete.aestronglyMeasurable
  unfold tubeCoinPathMeasure at hMap
  rw [Measure.infinitePi_map_eval] at hMap
  calc
    _ = ∫ b, g b ∂fair := hMap.symm
    _ = _ := by
      rw [integral_bernoulliMeasure]
      norm_num [Set.projIcc]
      ring

private theorem wait_measurable (i : ℕ) : Measurable (waits i) :=
  Measurable.of_discrete.comp (measurable_pi_apply i)

private theorem wait_zero_mass : 0 < tubeCoinPathMeasure {ω | waits 0 ω = 0} := by
  let S := {ω : ℕ → Bool | waits 0 ω = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun (wait_measurable 0) measurable_const
  have hIntegral : (∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂tubeCoinPathMeasure) = 1 / 2 := by
    simpa [S, indicator, waits, wait] using integral_coord (fun b => if wait b = 0 then 1 else 0) 0
  have hm : tubeCoinPathMeasure.real S = 1 / 2 := by
    simpa only [integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one] using hIntegral
  change 0 < tubeCoinPathMeasure S
  apply pos_iff_ne_zero.mpr
  intro hZero
  norm_num [Measure.real, hZero] at hm

private theorem wait_indep : iIndepFun waits tubeCoinPathMeasure :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => fair)
    (X := fun _ => wait) (fun _ => Measurable.of_discrete)

private theorem wait_ident (i : ℕ) : IdentDistrib (waits i) (waits 0)
    tubeCoinPathMeasure tubeCoinPathMeasure := by
  have h : IdentDistrib (fun ω : ℕ → Bool => ω i) (fun ω : ℕ → Bool => ω 0)
      tubeCoinPathMeasure tubeCoinPathMeasure :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      unfold tubeCoinPathMeasure
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  exact h.comp Measurable.of_discrete

private theorem wait_memLp (i : ℕ) : MemLp (waits i) 2 tubeCoinPathMeasure := by
  refine MemLp.of_bound (wait_measurable i).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  unfold waits wait
  split_ifs <;> simp

private theorem step_memLp (i : ℕ) : MemLp (steps i) 2 tubeCoinPathMeasure := by
  refine MemLp.of_bound (Measurable.of_discrete.comp (measurable_pi_apply i)).aestronglyMeasurable
    1 (.of_forall fun ω => ?_)
  unfold steps step
  split_ifs <;> simp

example :
    (∫ ω, waits 0 ω ∂tubeCoinPathMeasure) = 1 / 2 ∧
    0 < tubeCoinPathMeasure {ω | waits 0 ω = 0} ∧
    ∃ P : ℝ → (ℕ → Bool) → ℕ,
      (∀ t, Measurable (P t)) ∧
      (∀ᵐ ω ∂tubeCoinPathMeasure, ∀ t : ℝ, 0 ≤ t →
        tubeRenewalEpoch waits (P t ω) ω ≤ t ∧ t < tubeRenewalEpoch waits (P t ω + 1) ω) ∧
      Tendsto (fun t : ℝ => (∫ ω, (P t ω : ℝ) ∂tubeCoinPathMeasure) / t) atTop (𝓝 2) ∧
      Tendsto (fun t : ℝ =>
        tubeNetMSD tubeCoinPathMeasure tubeCoinPathMeasure P steps t / (2 * t)) atTop (𝓝 1) := by
  have hMean : (∫ ω, waits 0 ω ∂tubeCoinPathMeasure) = 1 / 2 := by
    simpa [waits, wait] using integral_coord wait 0
  have hPos : 0 < ∫ ω, waits 0 ω ∂tubeCoinPathMeasure := by rw [hMean]; norm_num
  have hInt := (wait_memLp 0).integrable (by norm_num)
  have hNonneg : ∀ᵐ ω ∂tubeCoinPathMeasure, ∀ i, 0 ≤ waits i ω := .of_forall fun ω i => by
    unfold waits wait
    split_ifs <;> norm_num
  obtain ⟨P, hP, hClock⟩ := exists_tube_renewal_count_finite_mean
    waits wait_measurable wait_indep wait_ident hInt hPos hNonneg
  refine ⟨hMean, wait_zero_mass, P, hP, hClock.mono (fun _ h => h.2), ?_, ?_⟩
  · have h := (tube_mean_renewal_count_finite_mean waits P wait_measurable wait_indep
      wait_ident hInt hPos hP hClock).2
    simpa [hMean] using h
  · have hInd : iIndepFun steps tubeCoinPathMeasure :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => fair)
        (X := fun _ => step) (fun _ => Measurable.of_discrete)
    have hStepMean (i : ℕ) : (∫ ω, steps i ω ∂tubeCoinPathMeasure) = 0 := by
      simpa [steps, step] using integral_coord step i
    have hStepVar (i : ℕ) : (∫ ω, (steps i ω) ^ 2 ∂tubeCoinPathMeasure) = 1 := by
      simp [steps, step]
    have h := tube_net_diffusivity_finite_mean waits P steps 1 wait_measurable wait_indep
      wait_ident hInt hPos hP hClock step_memLp (fun _ _ h => hInd.indepFun h) hStepMean hStepVar
    simpa [hMean] using h

end CoelestisTest.SoftMatter

