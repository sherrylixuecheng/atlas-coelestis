import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# RT-12 · Bell's tunnelling factor from the thermal average, and Wigner's correction

Bell's correction to classical transition-state theory for an ideal one-dimensional inverted
parabolic barrier. Energies `E` are measured from the barrier top, `β` is the inverse thermal
energy, `hbar` is the reduced Planck constant and `ωBarrier` is the positive magnitude of the
unstable angular frequency. The quantum transmission probability of the infinite inverted parabola,
`T(E) = 1 / (1 + exp(-2π E / (hbar ωBarrier)))` (Kemble), is an explicit hypothesis; its derivation
from the Schrödinger equation is not included.

The tunnelling correction `thermalTunnellingCorrection β T` is the Boltzmann-weighted transmission
`∫_ℝ T(E) e^{-βE} dE` divided by its classical value `∫_{E>0} e^{-βE} dE` for a unit step at the
barrier top. The results are:
* the thermal integral converges exactly above the crossover temperature, `β hbar ωBarrier < 2π`;
* there the correction equals Bell's factor `x / sin x`, with `x = β hbar ωBarrier / 2`;
* Bell's factor exceeds one for `0 < x < π`, and differs from Wigner's polynomial
  `1 + x² / 6 = 1 + (β hbar ωBarrier)² / 24` by a positive amount at most `x⁴ / 30` for
  `0 < x ≤ 1`; hence the same bounds hold for the thermal correction.

Proof sketch: with `a = 2π / (hbar ωBarrier)` and `s = β / a ∈ (0, 1)`, rescaling gives
`a ∫ T e^{-βE} dE = ∫ σ(t) e^{-st} dt`, where `σ` is the logistic function. The substitution
`y = σ(t)` turns this into the Beta integral `B(1 - s, s) = Γ(1 - s) Γ(s) = π / sin(π s)`.
The bounds on `x / sin x` come from the sine series.

Not covered: the scattering derivation of `T(E)`, truncated or anharmonic barriers, and Wigner's
`ħ²` correction for a general smooth barrier.
-/

namespace Coelestis.RateTheory

open MeasureTheory Set

/-- Bell's inverted-parabola TST multiplier on the physical branch `0 < x < π`. -/
noncomputable def bellParabolicFactor (x : ℝ) : ℝ := x / Real.sin x

/-- Wigner's leading parabolic-barrier correction, with `x = β ℏ ωBarrier / 2`. -/
noncomputable def wignerParabolicFactor (x : ℝ) : ℝ := 1 + x ^ 2 / 6

/-- The thermally averaged transmission `∫_ℝ T(E) e^{-βE} dE` divided by its classical value
`∫_{E>0} e^{-βE} dE` for a unit step at the barrier top. Energies are measured from the top. -/
noncomputable def thermalTunnellingCorrection (β : ℝ) (transmission : ℝ → ℝ) : ℝ :=
  (∫ E : ℝ, transmission E * Real.exp (-(β * E))) / ∫ E in Ioi (0 : ℝ), Real.exp (-(β * E))

/-- The Bell multiplier enhances the classical rate throughout its physical branch. -/
theorem one_lt_bellParabolicFactor (x : ℝ) (hx : 0 < x) (hCrossover : x < Real.pi) :
    1 < bellParabolicFactor x := by
  rw [bellParabolicFactor, lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hx hCrossover), one_mul]
  exact Real.sin_lt hx

/-- The difference between Bell's factor and the Wigner approximation is bounded by a
quartic remainder on a high-temperature interval. -/
theorem bellParabolicFactor_sub_wigner_bounds (x : ℝ) (hx : 0 < x) (hxUpper : x ≤ 1) :
    0 < bellParabolicFactor x - wignerParabolicFactor x ∧
      bellParabolicFactor x - wignerParabolicFactor x ≤ x ^ 4 / 30 := by
  have hxSq : x ^ 2 ≤ 1 := by nlinarith
  have hSinLower := Real.sin_ge_sub_cube hx.le
  have hSinUpper : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
    have hTaylor := Real.abs_sin_sub_sum_range_le
      (r := x) (by rwa [abs_of_pos hx]) 2
    norm_num [Finset.sum_range_succ, abs_of_pos hx] at hTaylor
    linarith [(abs_le.mp hTaylor).2]
  have hSinScale : 5 * x / 6 ≤ Real.sin x := by
    nlinarith [mul_le_mul_of_nonneg_left hxSq hx.le]
  have hSinPos : 0 < Real.sin x := by linarith
  have hWignerPos : 0 ≤ wignerParabolicFactor x := by
    unfold wignerParabolicFactor
    positivity
  have hWignerUpper : wignerParabolicFactor x ≤ 7 / 6 := by
    unfold wignerParabolicFactor
    linarith
  have hNumerator : bellParabolicFactor x - wignerParabolicFactor x =
      (x - wignerParabolicFactor x * Real.sin x) / Real.sin x := by
    unfold bellParabolicFactor
    field_simp
  rw [hNumerator]
  constructor
  · apply div_pos _ hSinPos
    have hScaledUpper := mul_le_mul_of_nonneg_left hSinUpper hWignerPos
    have hScaledWigner := mul_le_mul_of_nonneg_right hWignerUpper
      (show 0 ≤ x ^ 5 / 120 by positivity)
    unfold wignerParabolicFactor at hScaledUpper hScaledWigner ⊢
    nlinarith [show 0 < x ^ 5 by positivity]
  · apply (div_le_iff₀ hSinPos).2
    have hScaledLower := mul_le_mul_of_nonneg_left hSinLower hWignerPos
    have hQuarticScale := mul_le_mul_of_nonneg_left hSinScale
      (show 0 ≤ x ^ 4 / 30 by positivity)
    unfold wignerParabolicFactor at hScaledLower ⊢
    nlinarith

/-! ### Proof-only lemmas -/

/-- Euler reflection in Beta form: `∫₀¹ y^{-s} (1-y)^{s-1} dy = π / sin(π s)`. -/
private theorem betaReflection_real (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ∫ y in Ioo (0 : ℝ) 1, y ^ (-s) * (1 - y) ^ (s - 1) = Real.pi / Real.sin (Real.pi * s) := by
  have hBeta := Complex.betaIntegral_eq_Gamma_mul_div (1 - (s : ℂ)) (s : ℂ)
    (by simp [hs1]) (by simp [hs])
  have hLeft : Complex.betaIntegral (1 - (s : ℂ)) (s : ℂ) =
      ((∫ y in (0 : ℝ)..1, y ^ (-s) * (1 - y) ^ (s - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le zero_le_one] at hy
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hy.1, Complex.ofReal_cpow (by linarith [hy.2])]
    push_cast
    ring_nf
  have hRight : Complex.Gamma (1 - (s : ℂ)) * Complex.Gamma s / Complex.Gamma (1 - s + s) =
      ((Real.pi / Real.sin (Real.pi * s) : ℝ) : ℂ) := by
    rw [sub_add_cancel, Complex.Gamma_one, div_one, mul_comm,
      show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
      Real.Gamma_mul_Gamma_one_sub]
  have hEq := hLeft.symm.trans (hBeta.trans hRight)
  rw [Complex.ofReal_inj, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hEq
  exact hEq

/-- Logistic substitution: `∫_ℝ σ(t) e^{-st} dt = π / sin(π s)` for `0 < s < 1`. -/
private theorem integral_sigmoid_mul_exp (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    ∫ t : ℝ, Real.sigmoid t * Real.exp (-(s * t)) = Real.pi / Real.sin (Real.pi * s) := by
  have hCov := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_sigmoid t).hasDerivWithinAt) Real.sigmoid_injective.injOn
    (fun y : ℝ => y ^ (-s) * (1 - y) ^ (s - 1))
  rw [image_univ, Real.range_sigmoid, betaReflection_real s hs hs1, Measure.restrict_univ] at hCov
  rw [hCov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hp := Real.sigmoid_pos t
  have he := Real.exp_pos (-t)
  have hq : 1 - Real.sigmoid t = Real.sigmoid t * Real.exp (-t) := by
    rw [Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
  simp only [smul_eq_mul]
  rw [hq, abs_of_pos (by positivity), Real.mul_rpow hp.le he.le, ← Real.exp_mul]
  have hSplit : Real.sigmoid t ^ (-s) * Real.sigmoid t ^ (s - 1) = (Real.sigmoid t)⁻¹ := by
    rw [← Real.rpow_add hp, show -s + (s - 1) = -1 by ring, Real.rpow_neg_one]
  have hExp : Real.exp (-t) ^ (s - 1) * Real.exp (-t) = Real.exp (-(s * t)) := by
    rw [← Real.exp_mul, ← Real.exp_add]; ring_nf
  symm
  calc Real.sigmoid t * (Real.sigmoid t * Real.exp (-t)) *
        (Real.sigmoid t ^ (-s) * (Real.sigmoid t ^ (s - 1) * Real.exp (-t * (s - 1))))
      = Real.sigmoid t * Real.sigmoid t * (Real.sigmoid t ^ (-s) * Real.sigmoid t ^ (s - 1)) *
          (Real.exp (-t) ^ (s - 1) * Real.exp (-t)) := by rw [Real.exp_mul]; ring
    _ = Real.sigmoid t * Real.exp (-(s * t)) := by
          rw [hSplit, hExp]; field_simp


private theorem parabolicTransmission_eq_sigmoid {hbar ωBarrier : ℝ} {transmission : ℝ → ℝ}
    (hTransmission : ∀ E, transmission E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ωBarrier))))) :
    transmission = fun E => Real.sigmoid (2 * Real.pi / (hbar * ωBarrier) * E) := by
  funext E
  rw [hTransmission, Real.sigmoid_def, one_div]
  congr 3
  ring

private theorem integral_exp_neg_mul_Ioi_zero {β : ℝ} (hβ : 0 < β) :
    ∫ E in Ioi (0 : ℝ), Real.exp (-(β * E)) = 1 / β := by
  have h := integral_exp_mul_Ioi (a := -β) (by linarith) 0
  simp only [mul_zero, Real.exp_zero, neg_mul] at h
  rw [h]; field_simp

/-- The Boltzmann-weighted parabolic-barrier transmission is integrable exactly above the
crossover temperature `β hbar ωBarrier < 2π`. -/
theorem integrable_parabolicTransmission_iff {β hbar ωBarrier : ℝ} {transmission : ℝ → ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hTransmission : ∀ E, transmission E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ωBarrier))))) :
    Integrable (fun E => transmission E * Real.exp (-(β * E))) ↔
      β * hbar * ωBarrier < 2 * Real.pi := by
  rw [parabolicTransmission_eq_sigmoid hTransmission]
  set a := 2 * Real.pi / (hbar * ωBarrier) with ha_def
  have ha : 0 < a := by positivity
  have hIff : β * hbar * ωBarrier < 2 * Real.pi ↔ β < a := by
    rw [ha_def, lt_div_iff₀ (by positivity), mul_assoc]
  rw [hIff]
  have hCont : Continuous fun E => Real.sigmoid (a * E) * Real.exp (-(β * E)) := by
    fun_prop
  have hPos : ∀ E, 0 ≤ Real.sigmoid (a * E) * Real.exp (-(β * E)) := fun E => by
    have := Real.sigmoid_pos (a * E); positivity
  constructor
  · intro hInt
    by_contra hNot
    push Not at hNot
    have hLower : ∀ E ∈ Iic (0 : ℝ),
        (1 / 2 : ℝ) ≤ ‖Real.sigmoid (a * E) * Real.exp (-(β * E))‖ := by
      intro E hE
      rw [Real.norm_of_nonneg (hPos E), Real.sigmoid_def]
      have hE' : (0 : ℝ) ≤ -E := by simpa using hE
      have h1 : 1 ≤ Real.exp (-(a * E)) := Real.one_le_exp (by nlinarith)
      have h2 : Real.exp (-(a * E)) ≤ Real.exp (-(β * E)) :=
        Real.exp_le_exp.2 (by nlinarith)
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    have hFin := (hInt.integrableOn (s := Iic (0 : ℝ))).measure_norm_ge_lt_top
      (ε := 1 / 2) (by norm_num)
    have hInf : volume.restrict (Iic (0 : ℝ))
        {E | (1 / 2 : ℝ) ≤ ‖Real.sigmoid (a * E) * Real.exp (-(β * E))‖} = ⊤ := by
      apply top_unique
      calc (⊤ : ENNReal) = volume.restrict (Iic (0 : ℝ)) (Iic 0) := by
            rw [Measure.restrict_apply_self, Real.volume_Iic]
        _ ≤ _ := measure_mono fun E hE => hLower E hE
    exact absurd hInf hFin.ne
  · intro hLt
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic (a := a - β) (by linarith) 0).mono'
        hCont.aestronglyMeasurable.restrict ?_
      refine (ae_restrict_mem measurableSet_Iic).mono fun E hE => ?_
      rw [Real.norm_of_nonneg (hPos E), Real.sigmoid_def, ← div_eq_inv_mul,
        div_le_iff₀ (by positivity)]
      have : Real.exp ((a - β) * E) * Real.exp (-(a * E)) = Real.exp (-(β * E)) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos ((a - β) * E)]
    · refine (exp_neg_integrableOn_Ioi 0 hβ).mono' hCont.aestronglyMeasurable.restrict ?_
      refine Filter.Eventually.of_forall fun E => ?_
      rw [Real.norm_of_nonneg (hPos E), neg_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.sigmoid_le_one _)

/-- Bell's factor is the thermal average of the parabolic-barrier transmission:
the correction equals `x / sin x` with `x = β hbar ωBarrier / 2`. -/
theorem thermalTunnellingCorrection_parabolic {β hbar ωBarrier : ℝ} {transmission : ℝ → ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hTransmission : ∀ E, transmission E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ωBarrier)))))
    (hCrossover : β * hbar * ωBarrier < 2 * Real.pi) :
    thermalTunnellingCorrection β transmission =
      bellParabolicFactor (β * hbar * ωBarrier / 2) := by
  rw [thermalTunnellingCorrection, parabolicTransmission_eq_sigmoid hTransmission,
    integral_exp_neg_mul_Ioi_zero hβ]
  set a := 2 * Real.pi / (hbar * ωBarrier) with ha_def
  have ha : 0 < a := by positivity
  set s := β / a with hs_def
  have hs : 0 < s := by positivity
  have hs1 : s < 1 := by
    rw [hs_def, div_lt_one ha, ha_def, lt_div_iff₀ (by positivity), ← mul_assoc]
    exact hCrossover
  have hIntegrand : (fun E => Real.sigmoid (a * E) * Real.exp (-(β * E))) =
      fun E => Real.sigmoid (a * E) * Real.exp (-(s * (a * E))) := by
    funext E
    simp only [hs_def]
    congr 3
    field_simp
  have hComp : ∫ E : ℝ, Real.sigmoid (a * E) * Real.exp (-(s * (a * E))) =
      |a⁻¹| • ∫ t : ℝ, Real.sigmoid t * Real.exp (-(s * t)) :=
    Measure.integral_comp_mul_left (fun t => Real.sigmoid t * Real.exp (-(s * t))) a
  have hArg : Real.pi * s = β * hbar * ωBarrier / 2 := by
    rw [hs_def, ha_def]; field_simp
  rw [hIntegrand, hComp, integral_sigmoid_mul_exp s hs hs1, hArg,
    abs_of_pos (inv_pos.2 ha), smul_eq_mul, bellParabolicFactor]
  rw [← hArg]
  field_simp
  rw [hs_def]; field_simp

/-- Wigner's term is the leading high-temperature correction to the thermal average: for
`β hbar ωBarrier ≤ 2` the correction exceeds `1 + (β hbar ωBarrier)² / 24` by at most `x⁴ / 30`. -/
theorem thermalTunnellingCorrection_sub_wigner_bounds {β hbar ωBarrier : ℝ}
    {transmission : ℝ → ℝ}
    (hβ : 0 < β) (hhbar : 0 < hbar) (hBarrier : 0 < ωBarrier)
    (hTransmission : ∀ E, transmission E =
      1 / (1 + Real.exp (-(2 * Real.pi * E / (hbar * ωBarrier)))))
    (hHighTemperature : β * hbar * ωBarrier ≤ 2) :
    0 < thermalTunnellingCorrection β transmission -
        wignerParabolicFactor (β * hbar * ωBarrier / 2) ∧
      thermalTunnellingCorrection β transmission -
          wignerParabolicFactor (β * hbar * ωBarrier / 2) ≤
        (β * hbar * ωBarrier / 2) ^ 4 / 30 := by
  have hCrossover : β * hbar * ωBarrier < 2 * Real.pi := by
    linarith [Real.two_le_pi]
  rw [thermalTunnellingCorrection_parabolic hβ hhbar hBarrier hTransmission hCrossover]
  exact bellParabolicFactor_sub_wigner_bounds _ (by positivity) (by linarith)

end Coelestis.RateTheory
