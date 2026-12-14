import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Occupation localization for the Lieb–Oxford bound (DF-07)

At a fixed center and radius, the local pair contribution is half the expected
factorial second moment of the particle count. After subtracting half the squared
mean, two lower bounds follow from variance and from nonnegativity of the pair
count. With a cubic-in-radius majorant for the mean, their minimum has an explicit
integral against the inverse-fifth-power radius weight. The Coulomb ball-overlap
representation and the maximal-function estimate are separate continuum steps.
-/

namespace Coelestis.DFT

open MeasureTheory Set
open scoped Real

set_option autoImplicit false

/-- The local indirect pair contribution when the occupation of a region is the
random natural number `n` on a probability space. -/
noncomputable def localIndirectPair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : Ω → ℕ) : ℝ :=
  ((∫ ω, (n ω : ℝ) * ((n ω : ℝ) - 1) ∂μ) - (∫ ω, (n ω : ℝ) ∂μ) ^ 2) / 2

/-- The variance and pair-count estimates hold simultaneously for any joint law. -/
theorem localIndirectPair_ge_neg_min {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : Ω → ℕ)
    (hmean : Integrable (fun ω ↦ (n ω : ℝ)) μ)
    (hsq : Integrable (fun ω ↦ (n ω : ℝ) ^ 2) μ) :
    -(min (∫ ω, (n ω : ℝ) ∂μ) ((∫ ω, (n ω : ℝ) ∂μ) ^ 2)) / 2 ≤
      localIndirectPair μ n := by
  let m := ∫ ω, (n ω : ℝ) ∂μ
  have hfactorial :
      (∫ ω, (n ω : ℝ) * ((n ω : ℝ) - 1) ∂μ) =
        (∫ ω, (n ω : ℝ) ^ 2 ∂μ) - m := by
    simp_rw [mul_sub, mul_one, ← pow_two]
    exact integral_sub hsq hmean
  have hvariance : m ^ 2 ≤ ∫ ω, (n ω : ℝ) ^ 2 ∂μ := by
    have hnonneg : 0 ≤ ∫ ω, ((n ω : ℝ) - m) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hlinear : Integrable (fun ω ↦ (2 * m) * (n ω : ℝ)) μ :=
      hmean.const_mul (2 * m)
    have hrewrite :
        (fun ω ↦ ((n ω : ℝ) - m) ^ 2) =
          fun ω ↦ (n ω : ℝ) ^ 2 - (2 * m) * (n ω : ℝ) + m ^ 2 := by
      funext ω
      ring
    rw [hrewrite] at hnonneg
    change 0 ≤ ∫ ω, ((fun ω ↦ (n ω : ℝ) ^ 2) -
      (fun ω ↦ (2 * m) * (n ω : ℝ))) ω + m ^ 2 ∂μ at hnonneg
    rw [integral_add (hsq.sub hlinear) (integrable_const _)] at hnonneg
    simp only [Pi.sub_apply] at hnonneg
    rw [integral_sub hsq hlinear, integral_const_mul, integral_const] at hnonneg
    simp only [probReal_univ, one_smul] at hnonneg
    change 0 ≤ (∫ ω, (n ω : ℝ) ^ 2 ∂μ) - (2 * m) * m + m ^ 2 at hnonneg
    nlinarith
  have hpair : 0 ≤ ∫ ω, (n ω : ℝ) * ((n ω : ℝ) - 1) ∂μ := by
    apply integral_nonneg
    intro ω
    rcases Nat.eq_zero_or_pos (n ω) with hz | hp
    · simp [hz]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hp))
  change -min m (m ^ 2) / 2 ≤
    ((∫ ω, (n ω : ℝ) * ((n ω : ℝ) - 1) ∂μ) - m ^ 2) / 2
  rcases le_total m (m ^ 2) with hm | hm
  · rw [min_eq_left hm]
    linarith
  · rw [min_eq_right hm]
    linarith

/-- Radius envelope after multiplying the minimum of `a r³` and `(a r³)²`
by the inverse-fifth-power weight, for positive radii. -/
noncomputable def liebOxfordRadiusEnvelope (a r : ℝ) : ℝ :=
  min (a ^ 2 * r) (a / r ^ 2)

/-- The cutoff `r = a⁻¹ᐟ³` gives the density exponent `4/3`. -/
theorem integral_liebOxfordRadiusEnvelope {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (liebOxfordRadiusEnvelope a) (Ioi (0 : ℝ)) ∧
      (∫ r in Ioi (0 : ℝ), liebOxfordRadiusEnvelope a r) =
        (3 / 2 : ℝ) * a ^ (4 / 3 : ℝ) := by
  rcases ha.eq_or_lt with rfl | ha
  · have hzero : liebOxfordRadiusEnvelope 0 = 0 := by
      funext r
      simp [liebOxfordRadiusEnvelope]
    rw [hzero]
    exact ⟨integrable_zero _ _ _, by norm_num [Real.zero_rpow]⟩
  let u := a ^ (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ha _
  have hu3 : u ^ 3 = a := by
    rw [show u ^ 3 = a ^ ((1 / 3 : ℝ) * 3) from
      (Real.rpow_mul_natCast ha.le (1 / 3) 3).symm]
    norm_num
  have hu4 : u ^ 4 = a ^ (4 / 3 : ℝ) := by
    rw [show u ^ 4 = a ^ ((1 / 3 : ℝ) * 4) from
      (Real.rpow_mul_natCast ha.le (1 / 3) 4).symm]
    congr 1
    norm_num
  have hcut : 0 < u⁻¹ := inv_pos.mpr hu
  have hcompare (r : ℝ) (hr : 0 < r) :
      a ^ 2 * r ≤ a / r ^ 2 ↔ r ≤ u⁻¹ := by
    rw [le_div_iff₀ (sq_pos_of_pos hr), inv_eq_one_div, le_div_iff₀ hu]
    constructor
    · intro h
      by_contra! hlt
      have hc := pow_lt_pow_left₀ hlt
        (by norm_num : (0 : ℝ) ≤ 1) (by decide : 3 ≠ 0)
      rw [mul_pow, hu3, one_pow] at hc
      nlinarith [mul_lt_mul_of_pos_right hc ha]
    · intro h
      have hc := pow_le_pow_left₀ (show 0 ≤ r * u by positivity) h 3
      rw [mul_pow, hu3, one_pow] at hc
      nlinarith [mul_le_mul_of_nonneg_right hc ha.le]
  have hsmall :
      EqOn (liebOxfordRadiusEnvelope a) (fun r ↦ a ^ 2 * r) (Ioc 0 u⁻¹) :=
    fun r hr ↦ min_eq_left ((hcompare r hr.1).2 hr.2)
  have hlarge :
      EqOn (liebOxfordRadiusEnvelope a) (fun r ↦ a * r ^ (-2 : ℝ)) (Ioi u⁻¹) := by
    intro r hr
    have hrpos : 0 < r := hcut.trans hr
    rw [liebOxfordRadiusEnvelope, min_eq_right (le_of_not_ge fun h ↦
      not_le_of_gt hr ((hcompare r hrpos).1 h))]
    simp [Real.rpow_neg hrpos.le, div_eq_mul_inv]
  have hiSmall : IntegrableOn (fun r ↦ a ^ 2 * r) (Ioc 0 u⁻¹) volume :=
    ((continuous_const.mul continuous_id).intervalIntegrable 0 u⁻¹).1
  have hiLarge : IntegrableOn (fun r ↦ a * r ^ (-2 : ℝ)) (Ioi u⁻¹) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hcut).const_mul a
  have hiSmall' := hiSmall.congr_fun hsmall.symm measurableSet_Ioc
  have hiLarge' := hiLarge.congr_fun hlarge.symm measurableSet_Ioi
  refine ⟨Ioc_union_Ioi_eq_Ioi hcut.le ▸ hiSmall'.union hiLarge', ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hcut.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hiSmall' hiLarge',
    setIntegral_congr_fun measurableSet_Ioc hsmall,
    setIntegral_congr_fun measurableSet_Ioi hlarge,
    ← intervalIntegral.integral_of_le hcut.le, intervalIntegral.integral_const_mul,
    integral_id, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hcut]
  norm_num [Real.rpow_neg, hcut.le, Real.rpow_one]
  rw [← hu4, ← hu3]
  field_simp
  ring

/-- Integrating the localized indirect contribution over the radii at one fixed
center. The cubic upper bound on the mean occupation is the input supplied by a
ball-average majorant in the continuum application. -/
theorem localIndirectPair_radius_lower_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℝ → Ω → ℕ) {a : ℝ}
    (ha : 0 ≤ a)
    (hmean : ∀ r > 0, Integrable (fun ω ↦ (n r ω : ℝ)) μ)
    (hsq : ∀ r > 0, Integrable (fun ω ↦ (n r ω : ℝ) ^ 2) μ)
    (hball : ∀ r > 0, (∫ ω, (n r ω : ℝ) ∂μ) ≤ a * r ^ 3)
    (henergy : IntegrableOn (fun r ↦ localIndirectPair μ (n r) / r ^ 5) (Ioi 0)) :
    -(3 / 4 : ℝ) * a ^ (4 / 3 : ℝ) ≤
      ∫ r in Ioi (0 : ℝ), localIndirectPair μ (n r) / r ^ 5 := by
  obtain ⟨henvelope, hvalue⟩ := integral_liebOxfordRadiusEnvelope ha
  have hcompare : ∀ r ∈ Ioi (0 : ℝ),
      -(1 / 2 : ℝ) * liebOxfordRadiusEnvelope a r ≤
        localIndirectPair μ (n r) / r ^ 5 := by
    intro r hr
    have hrpos : 0 < r := hr
    let m := ∫ ω, (n r ω : ℝ) ∂μ
    have hm : 0 ≤ m := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hmin : min m (m ^ 2) ≤ min (a * r ^ 3) ((a * r ^ 3) ^ 2) :=
      min_le_min (hball r hrpos) (pow_le_pow_left₀ hm (hball r hrpos) 2)
    have hpair := localIndirectPair_ge_neg_min μ (n r) (hmean r hrpos) (hsq r hrpos)
    change -min m (m ^ 2) / 2 ≤ localIndirectPair μ (n r) at hpair
    have hweight : 0 < r ^ 5 := pow_pos hrpos _
    have hscaled :
        min (a * r ^ 3) ((a * r ^ 3) ^ 2) / r ^ 5 = liebOxfordRadiusEnvelope a r := by
      rw [← min_div_div_right hweight.le, liebOxfordRadiusEnvelope, min_comm]
      congr 1 <;> field_simp
    rw [← hscaled, le_div_iff₀ hweight]
    rw [mul_assoc, div_mul_cancel₀ _ hweight.ne']
    linarith
  have hmono := setIntegral_mono_on (henvelope.const_mul (-(1 / 2 : ℝ))) henergy
    measurableSet_Ioi hcompare
  rw [integral_const_mul, hvalue] at hmono
  convert hmono using 1
  ring

end Coelestis.DFT
