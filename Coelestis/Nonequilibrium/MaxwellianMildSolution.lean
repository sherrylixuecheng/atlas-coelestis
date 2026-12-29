import BoltzmannGaussian.BoltzmannCharacteristicMild

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic

/-!
# Exact inhabitants of the cutoff-Boltzmann mild-solution structure (NE-22)

NE-22 takes a value of `CutoffBoltzmannMildSolution` as input. The homogeneous Maxwellian
`exp (-|v|²/2)` is one for every nonnegative angular kernel, every exponent and every pair of
measures, with the free-transport characteristics `x - t v` and any lifespan. Its gain is the
Maxwellian times the collision frequency, so the Duhamel formula reduces to
`e^{-νt/δ} + (1 - e^{-νt/δ}) = 1`.

The structure does not itself impose free transport: with zero kernel and the backward map `x`, a
time-independent density is an inhabitant although it is not transported.

Setting: velocity space `ℝ³`, raw Bochner integrals as in the vendored definitions.
Not covered: solutions with nontrivial prepared data, for which existence is still an input.
Catalogue id: NE-22. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.Nonequilibrium

open BoltzmannGaussian

/-- The raw gain of the centred Maxwellian is the Maxwellian times its collision frequency. -/
theorem maxwellian_gain_eq_frequency_mul (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (v : Velocity3) :
    rawNonlinearGainOperator μv μω γ β centeredMaxwellian v =
      centeredMaxwellian v * rawNonlinearFrequency μv μω γ β centeredMaxwellian v := by
  unfold rawNonlinearGainOperator rawNonlinearFrequency
  rw [← integral_const_mul]
  congr 1
  funext p
  unfold rawNonlinearGainDensity rawNonlinearFrequencyDensity
  rw [mul_assoc, centeredMaxwellian_product_invariant]
  ring

/-- Duhamel's formula with a constant rate and matching source. -/
theorem constant_rate_duhamel (c δ t : ℝ) :
    Real.exp (-(t * c) / δ) + (1 / δ) * ∫ s in (0 : ℝ)..t, Real.exp (-((t - s) * c) / δ) * c =
      1 := by
  by_cases hδ : δ = 0
  · simp [hδ]
  let F (s : ℝ) := δ * Real.exp (-((t - s) * c) / δ)
  have hDerivative (s : ℝ) :
      HasDerivAt F (Real.exp (-((t - s) * c) / δ) * c) s := by
    have hArg := ((((hasDerivAt_id s).const_sub t).mul_const c).neg).div_const δ
    convert hArg.exp.const_mul δ using 1
    · funext x
      rfl
    · simp
      field_simp [hδ] <;> ring
  have hIntegrable : IntervalIntegrable (fun s : ℝ => Real.exp (-((t - s) * c) / δ) * c)
      volume 0 t :=
    (show Continuous (fun s : ℝ => Real.exp (-((t - s) * c) / δ) * c) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDerivative s) hIntegrable]
  simp [F]
  field_simp [hδ] <;> ring

/-- The homogeneous Maxwellian as an exact mild solution with free-transport characteristics. -/
noncomputable def maxwellianMildSolution (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) (β : Direction3 → ℝ) (hKernel : ∀ ω, 0 ≤ β ω)
    (δ T : ℝ) (hScale : 0 < δ) (hLifespan : 0 ≤ T) :
    CutoffBoltzmannMildSolution Velocity3 μv μω γ β where
  delta := δ
  lifespan := T
  backward := fun t x v => x - t • v
  initial := fun _ => centeredMaxwellian
  solution := fun _ _ => centeredMaxwellian
  delta_pos := hScale
  lifespan_nonneg := hLifespan
  rate_nonneg := fun _ _ ω => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hKernel ω)
  solution_nonneg := fun _ _ _ _ => (Real.exp_pos _).le
  mild_identity := by
    intro t _ x v
    have h := constant_rate_duhamel
      (rawNonlinearFrequency μv μω γ β centeredMaxwellian v) δ t
    have hGain : ∫ s in (0 : ℝ)..t,
        Real.exp (-((t - s) * rawNonlinearFrequency μv μω γ β centeredMaxwellian v) / δ) *
          (centeredMaxwellian v * rawNonlinearFrequency μv μω γ β centeredMaxwellian v) =
        centeredMaxwellian v * ∫ s in (0 : ℝ)..t,
          Real.exp (-((t - s) * rawNonlinearFrequency μv μω γ β centeredMaxwellian v) / δ) *
            rawNonlinearFrequency μv μω γ β centeredMaxwellian v := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      ring
    unfold cutoffBoltzmannGainContribution cutoffBoltzmannCharacteristicGain
      cutoffBoltzmannCharacteristicFrequency
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      maxwellian_gain_eq_frequency_mul]
    rw [hGain]
    linear_combination (-centeredMaxwellian v) * h

/-- A static spatial profile with zero kernel and backward map `x`. -/
noncomputable def staticProfileMildSolution (μv : Measure Velocity3) (μω : Measure Direction3)
    (γ : ℝ) : CutoffBoltzmannMildSolution Velocity3 μv μω γ (fun _ => 0) where
  delta := 1
  lifespan := 1
  backward := fun _ x _ => x
  initial := fun x _ => ‖x‖
  solution := fun _ x _ => ‖x‖
  delta_pos := one_pos
  lifespan_nonneg := zero_le_one
  rate_nonneg := by
    intro v vstar ω
    simp [collisionRate]
  solution_nonneg := fun _ _ x _ => norm_nonneg x
  mild_identity := by
    intro t _ x v
    simp [cutoffBoltzmannGainContribution, cutoffBoltzmannCharacteristicGain,
      cutoffBoltzmannCharacteristicFrequency, rawNonlinearGainOperator, rawNonlinearFrequency,
      rawNonlinearGainDensity, rawNonlinearFrequencyDensity, collisionRate]

/-- The mild-solution structure does not imply collisionless transport for zero kernel. -/
theorem mildSolution_does_not_force_transport (μv : Measure Velocity3)
    (μω : Measure Direction3) (γ : ℝ) :
    ∃ H : CutoffBoltzmannMildSolution Velocity3 μv μω γ (fun _ => 0),
      ∃ t ∈ Set.Icc 0 H.lifespan, ∃ x v,
        H.solution t x v ≠ H.initial (x - t • v) v := by
  let v : Velocity3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : Velocity3 => u 0) h
    norm_num [v, EuclideanSpace.single] at h0
  refine ⟨staticProfileMildSolution μv μω γ, 1, by norm_num [staticProfileMildSolution], 0, v, ?_⟩
  simpa [staticProfileMildSolution] using (norm_pos_iff.mpr hv).ne

end Coelestis.Nonequilibrium
