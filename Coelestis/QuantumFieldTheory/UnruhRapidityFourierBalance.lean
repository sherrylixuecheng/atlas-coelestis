import Coelestis.QuantumFieldTheory.UnruhAcceleratedTwoPointStrip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Regulated Fourier detailed balance for the accelerated kernel (QF-24)

The complete rapidity kernel decays exponentially at both horizontal
ends, uniformly in the strip depth. Cauchy–Goursat shifts its weighted
Fourier integral between two interior horizontal contours. The exact
reversal of the two regulators then gives detailed balance with
effective strip depth `2π − 2ε` at finite regulator `ε`.
This is the dimensionless rapidity kernel. Passage to distributional
boundary Fourier transforms and physical detector normalization are
separate.
-/

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Fourier integral of the rapidity kernel on the horizontal line at
imaginary coordinate `y`, with the real Fourier phase. -/
noncomputable def unruhRapidityFourier (ω y : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(ω : ℂ) * I * x) * unruhRapidityKernel ((x : ℂ) + y * I)

private theorem unruh_kernel_horizontal_tail (z : ℂ) (hz : 1 ≤ |z.re|) :
    ‖unruhRapidityKernel z‖ ≤ 4 * Real.exp (-|z.re|) := by
  have hD₁ : Real.exp z.re - 1 ≤ ‖Complex.exp z - 1‖ := by
    simpa only [Complex.norm_exp, norm_one] using norm_sub_norm_le (Complex.exp z) (1 : ℂ)
  have hD₂ : 1 - Real.exp z.re ≤ ‖Complex.exp z - 1‖ := by
    calc
      _ ≤ ‖(1 : ℂ) - Complex.exp z‖ := by
        simpa only [Complex.norm_exp, norm_one] using norm_sub_norm_le (1 : ℂ) (Complex.exp z)
      _ = _ := norm_sub_rev _ _
  rw [unruhRapidityKernel, norm_div, norm_pow, Complex.norm_exp]
  by_cases h : 0 ≤ z.re
  · rw [abs_of_nonneg h] at hz ⊢
    have hTwo : 2 ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
    have hLow : Real.exp z.re / 2 ≤ ‖Complex.exp z - 1‖ := by linarith
    calc
      _ ≤ Real.exp z.re / (Real.exp z.re / 2) ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (sq_pos_of_pos (by positivity))
          (pow_le_pow_left₀ (by positivity) hLow 2)
      _ = _ := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos z.re).ne'] <;> ring
  · rw [abs_of_neg (lt_of_not_ge h)] at hz ⊢
    have hTwo : 2 ≤ Real.exp (-z.re) := by linarith [Real.add_one_le_exp (-z.re)]
    have hHalf : Real.exp z.re ≤ 1 / 2 := by
      have hExpInv : Real.exp z.re = (Real.exp (-z.re))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [hExpInv]
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hTwo
    have hLow : (1 / 2 : ℝ) ≤ ‖Complex.exp z - 1‖ := by linarith
    calc
      _ ≤ Real.exp z.re / (1 / 2 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) hLow 2)
      _ = _ := by rw [neg_neg]; ring

private noncomputable def unruhWeightedKernel (ω : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(ω : ℂ) * I * z) * unruhRapidityKernel z

private theorem unruh_weighted_holomorphic (ω : ℝ) {z : ℂ}
    (hLow : -2 * Real.pi < z.im) (hHigh : z.im < 0) :
    DifferentiableAt ℂ (unruhWeightedKernel ω) z := by
  unfold unruhWeightedKernel unruhRapidityKernel
  have hE : DifferentiableAt ℂ Complex.exp z := differentiable_exp.differentiableAt
  have hD : DifferentiableAt ℂ (fun w => (Complex.exp w - 1) ^ 2) z :=
    (hE.sub (differentiableAt_const 1)).pow 2
  have hNZ := pow_ne_zero 2 (sub_ne_zero.mpr (unruh_rapidity_exp_ne_one z hLow hHigh))
  exact (by fun_prop : DifferentiableAt ℂ (fun w => Complex.exp (-(ω : ℂ) * I * w)) z).mul
    (hE.div hD hNZ)

private theorem unruh_weighted_norm (ω : ℝ) (z : ℂ) :
    ‖unruhWeightedKernel ω z‖ = Real.exp (ω * z.im) * ‖unruhRapidityKernel z‖ := by
  have hRe : (-(ω : ℂ) * I * z).re = ω * z.im := by
    simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [unruhWeightedKernel, norm_mul, Complex.norm_exp, hRe]

private theorem unruh_exp_abs_integrable : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hL : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic one_pos 0).congr_fun
      (fun x hx => by simp [abs_of_nonpos (show x ≤ 0 from hx)]) measurableSet_Iic
  have hR : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun
      (fun x hx => by simp [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi
  have h := hL.union hR
  rwa [Iic_union_Ioi, integrableOn_univ] at h

private theorem unruh_weighted_line_integrable (ω y : ℝ)
    (hLow : -2 * Real.pi < y) (hHigh : y < 0) :
    Integrable (fun x : ℝ => unruhWeightedKernel ω ((x : ℂ) + y * I)) := by
  let f := fun x : ℝ => unruhWeightedKernel ω ((x : ℂ) + y * I)
  have hLine : Continuous (fun x : ℝ => (x : ℂ) + y * I) := by fun_prop
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (unruh_weighted_holomorphic ω (z := (x : ℂ) + y * I)
      (by simpa [Complex.mul_im] using hLow)
      (by simpa [Complex.mul_im] using hHigh)).continuousAt.comp'
      (f := fun u : ℝ => (u : ℂ) + y * I) hLine.continuousAt
  let S := Icc (-1 : ℝ) 1
  have hInside : IntegrableOn f S := hC.continuousOn.integrableOn_compact isCompact_Icc
  have hOutside : IntegrableOn f Sᶜ := by
    apply ((unruh_exp_abs_integrable.const_mul (4 * Real.exp (ω * y))).integrableOn).mono'
      (hC.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with x hx
    have hAbs : 1 ≤ |x| := le_of_not_ge (fun h => hx (abs_le.mp h))
    have hTail := unruh_kernel_horizontal_tail ((x : ℂ) + y * I)
      (by simpa [Complex.mul_re] using hAbs)
    change ‖unruhWeightedKernel ω ((x : ℂ) + y * I)‖ ≤ _
    rw [unruh_weighted_norm]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    calc
      _ ≤ Real.exp (ω * y) * (4 * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left (by simpa [Complex.mul_re] using hTail) (Real.exp_nonneg _)
      _ = _ := by ring
  rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
  exact ⟨hInside, hOutside⟩

private theorem unruh_vertical_edge_vanishes (ω l u s : ℝ)
    (hl : -2 * Real.pi < l) (hu : u < 0) (hlu : l ≤ u) (hs : |s| = 1) :
    Tendsto (fun R : ℝ => ∫ y in l..u, unruhWeightedKernel ω (((s * R : ℝ) : ℂ) + y * I))
      atTop (𝓝 0) := by
  let C := 4 * Real.exp (|ω| * (2 * Real.pi)) * |u - l|
  have hZero : Tendsto (fun R : ℝ => C * Real.exp (-R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  refine squeeze_zero_norm' ?_ hZero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR₀ : 0 ≤ R := by linarith
  have hS : |s * R| = R := by rw [abs_mul, hs, abs_of_nonneg hR₀, one_mul]
  have hNorm : ∀ y ∈ Ι l u, ‖unruhWeightedKernel ω (((s * R : ℝ) : ℂ) + y * I)‖ ≤
      4 * Real.exp (|ω| * (2 * Real.pi)) * Real.exp (-R) := by
    intro y hy
    rw [uIoc_of_le hlu] at hy
    have hyNeg : y ≤ 0 := hy.2.trans hu.le
    have hyAbs : |y| ≤ 2 * Real.pi := by rw [abs_of_nonpos hyNeg]; linarith [hy.1]
    have hArg : ω * y ≤ |ω| * (2 * Real.pi) := by
      calc
        ω * y ≤ |ω * y| := le_abs_self _
        _ = |ω| * |y| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hyAbs (abs_nonneg _)
    have hK := unruh_kernel_horizontal_tail (((s * R : ℝ) : ℂ) + y * I)
      (by simpa [Complex.mul_re, hS] using hR)
    rw [unruh_weighted_norm]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
      Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
    calc
      _ ≤ Real.exp (ω * y) * (4 * Real.exp (-R)) :=
        mul_le_mul_of_nonneg_left (by simpa [Complex.mul_re, hS] using hK) (Real.exp_nonneg _)
      _ ≤ Real.exp (|ω| * (2 * Real.pi)) * (4 * Real.exp (-R)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hArg) (by positivity)
      _ = _ := by ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hNorm).trans_eq (by unfold C; ring)

/-- Weighted Fourier contour integrals agree on any two interior
horizontal cuts of the rapidity strip. -/
theorem unruh_rapidity_fourier_contour_shift (ω l u : ℝ)
    (hl : -2 * Real.pi < l) (hu : u < 0) (hlu : l ≤ u) :
    (∫ x : ℝ, Complex.exp (-(ω : ℂ) * I * ((x : ℂ) + l * I)) *
      unruhRapidityKernel ((x : ℂ) + l * I)) =
    (∫ x : ℝ, Complex.exp (-(ω : ℂ) * I * ((x : ℂ) + u * I)) *
      unruhRapidityKernel ((x : ℂ) + u * I)) := by
  let F := unruhWeightedKernel ω
  have hL := intervalIntegral_tendsto_integral (unruh_weighted_line_integrable ω l hl
    (hlu.trans_lt hu)) tendsto_neg_atTop_atBot tendsto_id
  have hU := intervalIntegral_tendsto_integral (unruh_weighted_line_integrable ω u
    (hl.trans_le hlu) hu) tendsto_neg_atTop_atBot tendsto_id
  have hRight := unruh_vertical_edge_vanishes ω l u 1 hl hu hlu (by norm_num)
  have hLeft := unruh_vertical_edge_vanishes ω l u (-1) hl hu hlu (by norm_num)
  have hRight' : Tendsto (fun R : ℝ => ∫ y in l..u, F ((R : ℂ) + y * I)) atTop (𝓝 0) := by
    simpa only [F, one_mul] using hRight
  have hLeft' : Tendsto (fun R : ℝ => ∫ y in l..u, F ((-(R : ℂ)) + y * I)) atTop (𝓝 0) := by
    simpa only [F, neg_one_mul, Complex.ofReal_neg] using hLeft
  have hRect (R : ℝ) :
      (∫ x in -R..R, F ((x : ℂ) + l * I)) - (∫ x in -R..R, F ((x : ℂ) + u * I)) +
        I • (∫ y in l..u, F ((R : ℂ) + y * I)) -
        I • (∫ y in l..u, F ((-(R : ℂ)) + y * I)) = 0 := by
    let z : ℂ := ⟨-R, l⟩
    let w : ℂ := ⟨R, u⟩
    have hD : DifferentiableOn ℂ F ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
      intro v hv
      have hv' : v.im ∈ Icc l u := by simpa [z, w, uIcc_of_le hlu] using hv.2
      exact (unruh_weighted_holomorphic ω (hl.trans_le hv'.1)
        (hv'.2.trans_lt hu)).differentiableWithinAt
    simpa only [z, w, Complex.ofReal_neg] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w hD
  have hLimit : Tendsto (fun R : ℝ =>
      (∫ x in -R..R, F ((x : ℂ) + l * I)) - (∫ x in -R..R, F ((x : ℂ) + u * I)) +
        I • (∫ y in l..u, F ((R : ℂ) + y * I)) -
        I • (∫ y in l..u, F ((-(R : ℂ)) + y * I))) atTop
      (𝓝 ((∫ x : ℝ, F ((x : ℂ) + l * I)) - (∫ x : ℝ, F ((x : ℂ) + u * I)))) := by
    simpa only [F, id_eq, smul_zero, add_zero, sub_zero] using
      (((hL.sub hU).add (hRight'.const_smul I)).sub (hLeft'.const_smul I))
  have hLimit' : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop
      (𝓝 ((∫ x : ℝ, F ((x : ℂ) + l * I)) - (∫ x : ℝ, F ((x : ℂ) + u * I)))) :=
    hLimit.congr hRect
  exact sub_eq_zero.mp (tendsto_nhds_unique hLimit' tendsto_const_nhds)

private theorem unruh_rapidity_fourier_factor (ω y : ℝ) :
    (∫ x : ℝ, Complex.exp (-(ω : ℂ) * I * ((x : ℂ) + y * I)) *
      unruhRapidityKernel ((x : ℂ) + y * I)) =
      (Real.exp (ω * y) : ℂ) * unruhRapidityFourier ω y := by
  rw [unruhRapidityFourier, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    have hPhase : -(ω : ℂ) * I * ((x : ℂ) + y * I) =
        -(ω : ℂ) * I * x + (ω * y : ℝ) := by
      push_cast
      rw [mul_add]
      congr 1
      calc
        _ = -(ω : ℂ) * (y : ℂ) * I ^ 2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hPhase, Complex.exp_add, Complex.ofReal_exp]
    ring

/-- Exact regulated detailed balance on opposite thermal strip cuts. -/
theorem unruh_rapidity_fourier_regulated_balance (ω ε : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi) :
    unruhRapidityFourier ω (-ε) =
      (Real.exp (-(2 * Real.pi - 2 * ε) * ω) : ℂ) * unruhRapidityFourier (-ω) (-ε) := by
  let l := -(2 * Real.pi - ε)
  let u := -ε
  have hShift := unruh_rapidity_fourier_contour_shift ω l u
    (by dsimp [l]; linarith) (by dsimp [u]; linarith) (by dsimp [l, u]; linarith)
  rw [unruh_rapidity_fourier_factor, unruh_rapidity_fourier_factor] at hShift
  have hReflect : unruhRapidityFourier ω l = unruhRapidityFourier (-ω) u := by
    let f : ℝ → ℂ := fun x => Complex.exp (-((-ω : ℝ) : ℂ) * I * x) *
      unruhRapidityKernel ((x : ℂ) + u * I)
    calc
      _ = ∫ x : ℝ, f (-x) := by
        unfold unruhRapidityFourier
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          have hK := unruh_accelerated_reversed_regulator x ε hε (by linarith [Real.pi_pos])
          have hL : (x : ℂ) + l * I = (x : ℂ) - (2 * (Real.pi : ℂ) - ε) * I := by
            dsimp only [l]
            push_cast
            ring
          have hU : (((-x : ℝ) : ℂ)) + u * I = -(x : ℂ) - (ε : ℂ) * I := by
            dsimp only [u]
            push_cast
            ring
          dsimp only [f]
          rw [hL, hU, hK]
          push_cast
          congr 2 <;> ring
      _ = _ := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (Homeomorph.neg ℝ).measurableEmbedding f
  rw [hReflect] at hShift
  have hE : Real.exp (ω * l) = Real.exp (ω * u) * Real.exp (-(2 * Real.pi - 2 * ε) * ω) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [l, u]
    ring
  rw [hE, Complex.ofReal_mul, mul_assoc] at hShift
  have hNZ : (Real.exp (ω * u) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (ω * u)).ne'
  exact (mul_left_cancel₀ hNZ hShift).symm

end Coelestis.QuantumFieldTheory
