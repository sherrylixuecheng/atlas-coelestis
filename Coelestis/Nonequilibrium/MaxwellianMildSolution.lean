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
Catalogue id: NE-22. Draft author: Claude Opus 5.6. Unbuilt.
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
  have hDeriv (s : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (-((t - x) * c) / δ))
      (Real.exp (-((t - s) * c) / δ) * (c / δ)) s := by
    have hInner : HasDerivAt (fun x : ℝ => -((t - x) * c) / δ) (c / δ) s :=
      ((((hasDerivAt_id' s).const_sub t).mul_const c).fun_neg.div_const δ).congr_deriv (by ring)
    exact hInner.exp
  have hCont : Continuous fun s : ℝ => Real.exp (-((t - s) * c) / δ) * (c / δ) :=
    (Real.continuous_exp.comp
      (((continuous_const.sub continuous_id).mul continuous_const).neg.div_const δ)).mul
        continuous_const
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => hDeriv s) (hCont.intervalIntegrable 0 t)
  have hScale : (1 / δ) * ∫ s in (0 : ℝ)..t, Real.exp (-((t - s) * c) / δ) * c =
      ∫ s in (0 : ℝ)..t, Real.exp (-((t - s) * c) / δ) * (c / δ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  rw [hScale, hIntegral]
  simp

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
  refine ⟨staticProfileMildSolution μv μω γ, 1, ⟨zero_le_one, le_rfl⟩, 0,
    EuclideanSpace.single 0 1, ?_⟩
  change ‖(0 : Velocity3)‖ ≠ ‖(0 : Velocity3) - (1 : ℝ) • EuclideanSpace.single 0 1‖
  simp

end Coelestis.Nonequilibrium
