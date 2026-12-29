import Coelestis.SoftMatter.TubeCorrelatedReset
import Coelestis.SoftMatter.TubeCoinPathExit

/-! PS-92 · Overlapping adjacent fair signs give variance two and covariance one.
Three steps have second moment ten. On a separate 0/1 renewal clock the rate is four. -/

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

private def sign (b : Bool) : ℝ := if b then 1 else -1
private def signAt (i : ℕ) (ω : ℕ → Bool) := sign (ω i)
private def step (i : ℕ) (ω : ℕ → Bool) := signAt i ω + signAt (i + 1) ω
private def wait (b : Bool) : ℝ := if b then 1 else 0
private def waits (i : ℕ) (ω : ℕ → Bool) := wait (ω i)

private theorem fairCoordIntegral (g : Bool → ℝ) (i : ℕ) :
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

private theorem signLp (i : ℕ) : MemLp (signAt i) 2 tubeCoinPathMeasure := by
  refine MemLp.of_bound (Measurable.of_discrete.comp (measurable_pi_apply i)).aestronglyMeasurable
    1 (.of_forall fun ω => ?_)
  unfold signAt sign
  split_ifs <;> simp

private theorem signMean (i : ℕ) : (∫ ω, signAt i ω ∂tubeCoinPathMeasure) = 0 := by
  simpa [signAt, sign] using fairCoordIntegral sign i

private theorem signCovariance (i j : ℕ) :
    (∫ ω, signAt i ω * signAt j ω ∂tubeCoinPathMeasure) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp [signAt, sign, ← pow_two]
  · have hInd : iIndepFun signAt tubeCoinPathMeasure :=
      ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => fair)
        (X := fun _ => sign) (fun _ => Measurable.of_discrete)
    rw [(hInd.indepFun hij).integral_fun_mul_eq_mul_integral
      (signLp i).aestronglyMeasurable (signLp j).aestronglyMeasurable, signMean, zero_mul, ite_eq_right hij]

private theorem stepCovariance (i j : ℕ) :
    (∫ ω, step i ω * step j ω ∂tubeCoinPathMeasure) =
      ((if i = j then 1 else 0) + (if i = j + 1 then 1 else 0)) +
        ((if i + 1 = j then 1 else 0) + (if i + 1 = j + 1 then 1 else 0)) := by
  let p (r s : ℕ) (ω : ℕ → Bool) := signAt r ω * signAt s ω
  have hInt (r s : ℕ) : Integrable (p r s) tubeCoinPathMeasure :=
    (signLp r).integrable_mul (signLp s)
  calc
    _ = ∫ ω, ((p i j + p i (j + 1)) + (p (i + 1) j + p (i + 1) (j + 1))) ω
        ∂tubeCoinPathMeasure := by
      apply integral_congr_ae
      exact .of_forall fun ω => by simp only [step, p, Pi.add_apply]; ring
    _ = (∫ ω, (p i j + p i (j + 1)) ω ∂tubeCoinPathMeasure) +
        (∫ ω, (p (i + 1) j + p (i + 1) (j + 1)) ω ∂tubeCoinPathMeasure) :=
      integral_add ((hInt i j).add (hInt i (j + 1))) ((hInt (i + 1) j).add (hInt (i + 1) (j + 1)))
    _ = ((∫ ω, p i j ω ∂tubeCoinPathMeasure) + (∫ ω, p i (j + 1) ω ∂tubeCoinPathMeasure)) +
        ((∫ ω, p (i + 1) j ω ∂tubeCoinPathMeasure) +
          (∫ ω, p (i + 1) (j + 1) ω ∂tubeCoinPathMeasure)) :=
      congrArg₂ (· + ·) (integral_add (hInt i j) (hInt i (j + 1)))
        (integral_add (hInt (i + 1) j) (hInt (i + 1) (j + 1)))
    _ = _ := by simp only [p, signCovariance]

private theorem stepLp (i : ℕ) : MemLp (step i) 2 tubeCoinPathMeasure := (signLp i).add (signLp (i + 1))

private theorem stepMean (i : ℕ) : (∫ ω, step i ω ∂tubeCoinPathMeasure) = 0 := by
  unfold step
  rw [integral_add ((signLp i).integrable (by norm_num)) ((signLp (i + 1)).integrable (by norm_num)),
    signMean, signMean, add_zero]

private theorem stepVar (i : ℕ) : (∫ ω, (step i ω) ^ 2 ∂tubeCoinPathMeasure) = 2 := by
  norm_num [pow_two, stepCovariance]

private theorem stepAdjacent (i : ℕ) : (∫ ω, step i ω * step (i + 1) ω ∂tubeCoinPathMeasure) = 1 := by
  rw [stepCovariance]
  simp [show i ≠ i + 1 + 1 by omega]

private theorem stepOffBand (i j : ℕ) (hij : i + 1 < j) :
    (∫ ω, step i ω * step j ω ∂tubeCoinPathMeasure) = 0 := by
  rw [stepCovariance]
  simp [show i ≠ j by omega, show i ≠ j + 1 by omega, show i + 1 ≠ j by omega]

example : (∫ ω, (∑ i ∈ Finset.range 3, step i ω) ^ 2 ∂tubeCoinPathMeasure) = 10 := by
  calc
    _ = (3 : ℝ) * 2 + 2 * ((3 - 1 : ℕ) : ℝ) * 1 :=
      (tube_correlated_step_sum_sq step 2 1 stepLp stepMean stepVar stepAdjacent stepOffBand 3).2
    _ = _ := by norm_num

/-- The independent clock and the correlated increments can both come from copies of
the fair-coin sequence. The clock waits have values zero and one. -/
example : ∃ P : ℝ → (ℕ → Bool) → ℕ,
    Tendsto (fun t : ℝ => tubeNetMSD tubeCoinPathMeasure tubeCoinPathMeasure P step t / (2 * t))
      atTop (𝓝 4) := by
  have hMeas (i : ℕ) : Measurable (waits i) := Measurable.of_discrete.comp (measurable_pi_apply i)
  have hInd : iIndepFun waits tubeCoinPathMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ => fair)
      (X := fun _ => wait) (fun _ => Measurable.of_discrete)
  have hIdent (i : ℕ) : IdentDistrib (waits i) (waits 0) tubeCoinPathMeasure tubeCoinPathMeasure := by
    have h : IdentDistrib (fun ω : ℕ → Bool => ω i) (fun ω : ℕ → Bool => ω 0)
        tubeCoinPathMeasure tubeCoinPathMeasure :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
        unfold tubeCoinPathMeasure
        rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
    exact h.comp Measurable.of_discrete
  have hMean : (∫ ω, waits 0 ω ∂tubeCoinPathMeasure) = 1 / 2 := by
    simpa [waits, wait] using fairCoordIntegral wait 0
  have hPos : 0 < ∫ ω, waits 0 ω ∂tubeCoinPathMeasure := by rw [hMean]; norm_num
  have hBound (i : ℕ) (ω : ℕ → Bool) : ‖waits i ω‖ ≤ 1 := by
    unfold waits wait
    split_ifs <;> norm_num
  have hInt : Integrable (waits 0) tubeCoinPathMeasure :=
    (integrable_const 1).mono' (hMeas 0).aestronglyMeasurable (.of_forall (hBound 0))
  have hNonneg : ∀ᵐ ω ∂tubeCoinPathMeasure, ∀ i, 0 ≤ waits i ω := .of_forall fun ω i => by
    unfold waits wait
    split_ifs <;> norm_num
  obtain ⟨P, hP, hClock⟩ := exists_tube_renewal_count_finite_mean waits hMeas hInd hIdent hInt hPos hNonneg
  have h := tube_correlated_net_diffusivity_finite_mean waits P step 2 1 hMeas hInd hIdent hInt
    hPos hP hClock stepLp stepMean stepVar stepAdjacent stepOffBand
  refine ⟨P, ?_⟩
  rw [hMean] at h
  norm_num at h
  exact h

end CoelestisTest.SoftMatter
