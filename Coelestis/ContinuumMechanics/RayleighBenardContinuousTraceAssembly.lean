import Coelestis.ContinuumMechanics.RayleighBenardContinuousEquationAssembly
import Coelestis.ContinuumMechanics.RayleighBenardContinuousSmoothingAssembly
import AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# FL-20 · Physical plate traces from mixed Fourier coefficients

For an actual doubled-layer field, absolute summability of the horizontal
integrals of the signed coefficients and their first vertical weights gives
a continuous physical representative with continuous normal derivative.
Odd coefficients give zero value at heights zero and one. Even coefficients
give zero normal derivative at both plates. The horizontal Fourier transform
is the Lebesgue-space Plancherel transform. For compatible $L^2$ data and
positive Prandtl number, the Cartesian evolution satisfies these hypotheses
at every positive time, including its vertical-constant shear sector.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal FourierTransform NNReal lp

namespace Coelestis.ContinuumMechanics

local notation "X" => RayleighHorizontalFrequency
local notation "μ" => (volume : Measure X)
local notation "Circle₂" => AddCircle (2 : ℝ)
local notation "ν" => (AddCircle.haarAddCircle (T := (2 : ℝ)))

open scoped RealInnerProductSpace

private theorem horizontalFourier_proj {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (J : V →L[ℂ] ℂ) (f : Lp (α := X) V 2) :
    𝓕 (J.compLpL 2 μ f) = J.compLpL 2 μ (𝓕 f) := by
  let Q := J.compLpL 2 (volume : Measure X)
  change 𝓕 (Q f) = Q (𝓕 f)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (F := V) (p := 2) ENNReal.ofNat_ne_top) f
    (p := fun f => 𝓕 (Q f) = Q (𝓕 f)) ?_ ?_
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ X ℂ).continuous.comp Q.continuous)
      (Q.continuous.comp (Lp.fourierTransformₗᵢ X V).continuous)
  · intro φ
    have hLift (ψ : SchwartzMap X V) : Q (ψ.toLp 2 μ) = (ψ.postcompCLM J).toLp 2 μ := by
      apply Lp.ext
      filter_upwards [J.coeFn_compLpL (ψ.toLp 2 μ), ψ.coeFn_toLp (p := 2) two_ne_zero μ,
        (ψ.postcompCLM J).coeFn_toLp (p := 2) two_ne_zero μ] with x h1 h2 h3
      change Q (ψ.toLp 2 μ) x = J (ψ.toLp 2 μ x) at h1
      change (ψ.postcompCLM J).toLp 2 μ x = J (ψ x) at h3
      rw [h1, h2, h3]
    change 𝓕 (Q (φ.toLp 2 μ)) = Q (𝓕 (φ.toLp 2 μ))
    rw [hLift, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, hLift]
    congr 1
    ext x
    change 𝓕 (fun y => J (φ y)) x = J (𝓕 (fun y => φ y) x)
    rw [Real.fourier_eq, Real.fourier_eq,
      ← J.integral_comp_comm ((Real.fourierIntegral_convergent_iff x).2 φ.integrable)]
    apply integral_congr_ae
    filter_upwards with y
    simp [Circle.smul_def]

set_option maxHeartbeats 1000000 in
private theorem horizontalFourierInv_reflect (f : Lp ℂ 2 μ) :
    (𝓕⁻ f : Lp ℂ 2 μ) =
      Lp.compMeasurePreserving (Neg.neg : X → X) (Measure.measurePreserving_neg μ) (𝓕 f) := by
  let R := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (Neg.neg : X → X)
    (Measure.measurePreserving_neg μ)
  change 𝓕⁻ f = R (𝓕 f)
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (p := fun f => 𝓕⁻ f = R (𝓕 f)) ?_ ?_
  · exact isClosed_eq (Lp.fourierTransformₗᵢ X ℂ).symm.continuous
      (R.continuous.comp (Lp.fourierTransformₗᵢ X ℂ).continuous)
  · intro φ
    change 𝓕⁻ (φ.toLp 2 μ) = R (𝓕 (φ.toLp 2 μ))
    rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    let ψ : SchwartzMap X ℂ := 𝓕 φ
    let χ : SchwartzMap X ℂ := 𝓕⁻ φ
    have hCoe := (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae_eq_comp
      (ψ.coeFn_toLp (p := 2) two_ne_zero μ)
    filter_upwards [χ.coeFn_toLp (p := 2) two_ne_zero μ,
      Lp.coeFn_compMeasurePreserving (ψ.toLp 2 μ) (Measure.measurePreserving_neg μ), hCoe]
      with x h1 h2 h3
    change χ.toLp 2 μ x = R (ψ.toLp 2 μ) x
    change R (ψ.toLp 2 μ) x = ψ.toLp 2 μ (-x) at h2
    change ψ.toLp 2 μ (-x) = ψ (-x) at h3
    rw [h1, h2, h3]
    change ((𝓕⁻ φ : SchwartzMap X ℂ) : X → ℂ) x =
      ((𝓕 φ : SchwartzMap X ℂ) : X → ℂ) (-x)
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe]
    exact Real.fourierInv_eq_fourier_neg (φ : X → ℂ) x

private theorem horizontalFourierInv_integral {g : Lp ℂ 2 μ} (hg : Integrable (g : X → ℂ) μ) :
    (𝓕⁻ g : Lp ℂ 2 μ) =ᵐ[μ] fun x => (𝓕 (g : X → ℂ)) (-x) := by
  rw [horizontalFourierInv_reflect]
  have hm := Measure.measurePreserving_neg μ
  have hf : (𝓕 g : Lp ℂ 2 μ) =ᵐ[μ] 𝓕 (g : X → ℂ) := by
    have hL := Lp.memLp g
    have h := FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hg hL
    rwa [Lp.toLp_coeFn g hL] at h
  exact (Lp.coeFn_compMeasurePreserving _ hm).trans (hm.quasiMeasurePreserving.ae_eq_comp hf)

set_option maxHeartbeats 1000000 in
private theorem vertical_mode_horizontal_inverse [Fact (0 < (2 : ℝ))]
    (f : RayleighContinuousLayer)
    (h : ∀ j : ℤ, Integrable (fun ξ => rayleighLayerCoefficient f ξ j) μ) :
    ∀ᵐ x ∂μ, ∀ j : ℤ,
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr (f x) j =
        (𝓕 (fun ξ => rayleighLayerCoefficient f ξ j)) (-x) := by
  rw [ae_all_iff]
  intro j
  let b := AddCircle.fourierBasis (T := (2 : ℝ))
  let J := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 j :
    ℓ²(ℤ, ℂ) →L[ℂ] ℂ).comp b.repr.toLinearIsometry.toContinuousLinearMap
  let Q := J.compLpL 2 μ
  have hFourier := horizontalFourier_proj J f
  have hSpec : (𝓕 (Q f) : Lp ℂ 2 μ) =ᵐ[μ] fun ξ => rayleighLayerCoefficient f ξ j := by
    rw [hFourier]
    exact J.coeFn_compLpL _
  have hint : Integrable (⇑(𝓕 (Q f) : Lp ℂ 2 μ)) μ := (h j).congr hSpec.symm
  have hRec := horizontalFourierInv_integral hint
  rw [FourierTransform.fourierInv_fourier_eq] at hRec
  filter_upwards [J.coeFn_compLpL f, hRec] with x h1 h2
  change Q f x = b.repr (f x) j at h1
  exact h1.symm.trans (h2.trans (Real.fourier_congr_ae hSpec (-x)))

private theorem vertical_pointwise_synthesis [Fact (0 < (2 : ℝ))]
    (v : Lp ℂ 2 ν)
    (h : Summable (fun j : ℤ => ‖(AddCircle.fourierBasis (T := (2 : ℝ))).repr v j‖)) :
    ∀ᵐ z ∂ν, v z =
      ∑' j : ℤ, (AddCircle.fourierBasis (T := (2 : ℝ))).repr v j * AddCircle.fourier j z := by
  let b := AddCircle.fourierBasis (T := (2 : ℝ))
  let a := fun j : ℤ => b.repr v j
  let terms := fun j : ℤ => a j • b j
  have hsum : HasSum terms v := b.hasSum_repr v
  have hNorm : Summable (fun j : ℤ => ‖terms j‖) := by
    simpa only [terms, norm_smul, b.orthonormal.norm_eq_one, mul_one] using h
  have hcoe : ∀ᵐ z ∂ν, ∀ j : ℤ, terms j z = a j * AddCircle.fourier j z := by
    rw [ae_all_iff]
    intro j
    have hb : b j =ᵐ[ν] AddCircle.fourier j := by
      simpa only [b, AddCircle.coe_fourierBasis] using AddCircle.coeFn_fourierLp 2 j
    filter_upwards [Lp.coeFn_smul (a j) (b j), hb] with z h1 h2
    rw [h1]
    change a j * b j z = _
    rw [h2]
  have hV := Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hNorm)
  rw [hsum.tsum_eq] at hV
  filter_upwards [hV, hcoe] with z hz hcz
  rw [hz]
  exact tsum_congr hcz

private theorem circle_mode_norm (j : ℤ) (z : Circle₂) :
    ‖AddCircle.fourier j z‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

private theorem circle_mode_at_plate (j : ℤ) (z : ℝ) (hz : z = 0 ∨ z = 1) :
    AddCircle.fourier (-j) (z : Circle₂) = AddCircle.fourier j (z : Circle₂) := by
  have hFix : -(z : Circle₂) = (z : Circle₂) := by
    rcases hz with rfl | rfl
    · simp
    · rw [← AddCircle.coe_neg]
      have hOne : -(1 : ℝ) + 2 = 1 := by norm_num
      exact (AddCircle.coe_add_period (p := (2 : ℝ)) (-1)).symm.trans
        (congrArg (fun y : ℝ => (y : Circle₂)) hOne)
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, neg_zsmul, ← zsmul_neg, hFix]

set_option maxHeartbeats 1500000 in
/-- An actual mixed-Fourier field with integrable coefficients and a summable
first vertical moment has a continuous, vertically C¹ physical representative.
The same representative supplies the plate conditions for either parity. -/
theorem rayleigh_continuous_mixed_plate_traces [Fact (0 < (2 : ℝ))]
    (f : RayleighContinuousLayer)
    (hIntegrable : ∀ j : ℤ, Integrable (fun ξ => rayleighLayerCoefficient f ξ j) μ)
    (hSummable : Summable (fun j : ℤ =>
      (1 + Real.pi * |(j : ℝ)|) * ∫ ξ, ‖rayleighLayerCoefficient f ξ j‖ ∂μ)) :
    ∃ (u : X → Circle₂ → ℂ) (D : X → ℝ → ℂ),
      Continuous (fun w : X × Circle₂ => u w.1 w.2) ∧
      Continuous (fun w : X × ℝ => D w.1 w.2) ∧
      (∀ᵐ x ∂μ, ∀ᵐ z ∂ν, f x z = u x z) ∧
      (∀ x z, HasDerivAt (fun y : ℝ => u x (y : Circle₂)) (D x z) z) ∧
      ((∀ᵐ ξ ∂μ, ∀ j : ℤ,
          rayleighLayerCoefficient f ξ (-j) = -rayleighLayerCoefficient f ξ j) →
        ∀ x, u x (0 : ℝ) = 0 ∧ u x (1 : ℝ) = 0) ∧
      ((∀ᵐ ξ ∂μ, ∀ j : ℤ,
          rayleighLayerCoefficient f ξ (-j) = rayleighLayerCoefficient f ξ j) →
        ∀ x, D x 0 = 0 ∧ D x 1 = 0) := by
  let c := fun (j : ℤ) (ξ : X) => rayleighLayerCoefficient f ξ j
  let a := fun (j : ℤ) (x : X) => (𝓕 (c j)) (-x)
  let b := fun j : ℤ => ∫ ξ, ‖c j ξ‖ ∂μ
  let L := fun j : ℤ => (Real.pi : ℂ) * Complex.I * (j : ℂ)
  let u := fun (x : X) (z : Circle₂) => ∑' j, a j x * AddCircle.fourier j z
  let D := fun (x : X) (z : ℝ) => ∑' j, a j x * (L j * AddCircle.fourier j (z : Circle₂))
  have hB (j : ℤ) : 0 ≤ b j := integral_nonneg fun ξ => norm_nonneg _
  have hA (j : ℤ) (x : X) : ‖a j x‖ ≤ b j := Real.norm_fourier_le_integral_norm _ _
  have hL (j : ℤ) : ‖L j‖ = Real.pi * |(j : ℝ)| := by
    simp [L, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hSum0 : Summable b := hSummable.of_nonneg_of_le hB (fun j => by
    dsimp only [b, c]
    exact le_mul_of_one_le_left (hB j) (le_add_of_nonneg_right (mul_nonneg Real.pi_pos.le (abs_nonneg _))))
  have hSum1 : Summable (fun j => ‖L j‖ * b j) :=
    hSummable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (hB j)) (fun j => by
      rw [hL]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hB j))
  have hU (j : ℤ) (x : X) (z : Circle₂) : ‖a j x * AddCircle.fourier j z‖ ≤ b j := by
    rw [norm_mul, circle_mode_norm, mul_one]
    exact hA j x
  have hD (j : ℤ) (x : X) (z : ℝ) :
      ‖a j x * (L j * AddCircle.fourier j (z : Circle₂))‖ ≤ ‖L j‖ * b j := by
    rw [norm_mul, norm_mul, circle_mode_norm, mul_one, mul_comm ‖L j‖]
    exact mul_le_mul_of_nonneg_right (hA j x) (norm_nonneg _)
  have hAcont (j : ℤ) : Continuous (a j) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hIntegrable j)).comp continuous_neg
  have hu : Continuous (fun w : X × Circle₂ => u w.1 w.2) :=
    continuous_tsum (fun j => ((hAcont j).comp continuous_fst).mul
      ((AddCircle.fourier j).continuous.comp continuous_snd)) hSum0 (fun j w => hU j w.1 w.2)
  have hVert (j : ℤ) : Continuous (fun z : ℝ => AddCircle.fourier j (z : Circle₂)) :=
    (AddCircle.differentiable_fourier 2 j).continuous
  have hDc : Continuous (fun w : X × ℝ => D w.1 w.2) :=
    continuous_tsum (fun j => ((hAcont j).comp continuous_fst).mul
      (continuous_const.mul ((hVert j).comp continuous_snd))) hSum1 (fun j w => hD j w.1 w.2)
  refine ⟨u, D, hu, hDc, ?_, ?_, ?_, ?_⟩
  · filter_upwards [vertical_mode_horizontal_inverse f hIntegrable] with x hx
    have hSummableX : Summable (fun j : ℤ =>
        ‖(AddCircle.fourierBasis (T := (2 : ℝ))).repr (f x) j‖) :=
      hSum0.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by rw [hx]; exact hA j x)
    filter_upwards [vertical_pointwise_synthesis (f x) hSummableX] with z hz
    rw [hz]
    exact tsum_congr (fun j => by rw [hx])
  · intro x z
    refine hasDerivAt_tsum (𝕜 := ℝ) (y₀ := 0)
      (g := fun j y => a j x * AddCircle.fourier j (y : Circle₂))
      (g' := fun j y => a j x * (L j * AddCircle.fourier j (y : Circle₂)))
      hSum1 ?_ ?_ ?_ z
    · intro j y
      convert (AddCircle.hasDerivAt_fourier 2 j y).const_mul (a j x) using 1
      unfold L
      push_cast
      ring
    · exact fun j y => hD j x y
    · exact hSum0.of_norm_bounded (fun j => hU j x (0 : ℝ))
  · intro hOdd x
    have hAodd (j : ℤ) : a (-j) x = -a j x := by
      have hEq := Real.fourier_congr_ae (hOdd.mono (fun ξ hξ => hξ j)) (-x)
      change 𝓕 (c (-j)) (-x) = 𝓕 (-(c j)) (-x) at hEq
      calc
        a (-j) x = 𝓕 (-(c j)) (-x) := hEq
        _ = -a j x := by
          unfold a
          simp only [Real.fourier_eq, Pi.neg_apply, smul_neg, integral_neg]
    have hPlate (z : ℝ) (hz : z = 0 ∨ z = 1) : u x z = 0 := by
      have hNeg (j : ℤ) :
          a (-j) x * AddCircle.fourier (-j) (z : Circle₂) =
            -(a j x * AddCircle.fourier j (z : Circle₂)) := by
        rw [hAodd, circle_mode_at_plate j z hz, neg_mul]
      have hEq := (Equiv.neg ℤ).tsum_eq (fun j : ℤ => a j x * AddCircle.fourier j (z : Circle₂))
      change (∑' j : ℤ, a (-j) x * AddCircle.fourier (-j) (z : Circle₂)) = u x z at hEq
      simp_rw [hNeg, tsum_neg] at hEq
      exact CharZero.eq_neg_self_iff.mp hEq.symm
    exact ⟨hPlate 0 (Or.inl rfl), hPlate 1 (Or.inr rfl)⟩
  · intro hEven x
    have hAeven (j : ℤ) : a (-j) x = a j x :=
      Real.fourier_congr_ae (hEven.mono (fun ξ hξ => hξ j)) (-x)
    have hPlate (z : ℝ) (hz : z = 0 ∨ z = 1) : D x z = 0 := by
      have hNeg (j : ℤ) :
          a (-j) x * (L (-j) * AddCircle.fourier (-j) (z : Circle₂)) =
            -(a j x * (L j * AddCircle.fourier j (z : Circle₂))) := by
        rw [hAeven, circle_mode_at_plate j z hz]
        simp [L]
      have hEq := (Equiv.neg ℤ).tsum_eq (fun j : ℤ => a j x * (L j * AddCircle.fourier j (z : Circle₂)))
      change (∑' j : ℤ, a (-j) x * (L (-j) * AddCircle.fourier (-j) (z : Circle₂))) = D x z at hEq
      simp_rw [hNeg, tsum_neg] at hEq
      exact CharZero.eq_neg_self_iff.mp hEq.symm
    exact ⟨hPlate 0 (Or.inl rfl), hPlate 1 (Or.inr rfl)⟩

private theorem scalarZeroSectorIntegrable (d t : ℝ) (g : Lp ℂ 2 μ)
    {E : X → ℝ} (hE : Integrable E μ)
    (hDom : ∀ ξ, ‖rayleighContinuousTransverseZero d t ξ (g ξ)‖ ≤ E ξ) :
    Integrable (fun ξ => rayleighContinuousTransverseZero d t ξ (g ξ)) μ := by
  have hExp : Continuous (fun ξ : X => Real.exp (-(d * ‖ξ‖ ^ 2) * t)) := by fun_prop
  have hReal : AEStronglyMeasurable (fun ξ : X => Complex.ofReal
      (Real.exp (-(d * ‖ξ‖ ^ 2) * t))) μ :=
    (Complex.continuous_ofReal.comp hExp).measurable.aestronglyMeasurable
  exact hE.mono' (hReal.mul (Lp.aestronglyMeasurable g)) (ae_of_all _ hDom)

private theorem scalarZeroSectorProjection [Fact (0 < (2 : ℝ))]
    (w : RayleighContinuousLayer) :
    ∃ g : Lp ℂ 2 μ, (𝓕 g : Lp ℂ 2 μ) =ᵐ[μ] fun ξ => rayleighLayerCoefficient w ξ 0 := by
  let J := (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 0 :
    ℓ²(ℤ, ℂ) →L[ℂ] ℂ).comp
      (AddCircle.fourierBasis (T := (2 : ℝ))).repr.toLinearIsometry.toContinuousLinearMap
  refine ⟨J.compLpL 2 μ w, ?_⟩
  rw [horizontalFourier_proj]
  exact J.coeFn_compLpL _

private theorem signedVerticalMoments (c : X → ℤ → ℂ) (a : X → ℕ → ℂ)
    (phaseP phaseM : ℂ)
    (hIntZero : Integrable (fun ξ => c ξ 0) μ)
    (hAPos : ∀ n, Integrable (fun ξ => a ξ n) μ)
    (hP : ∀ n : ℕ, (fun ξ => c ξ ((n : ℤ) + 1)) =ᵐ[μ] fun ξ => phaseP * a ξ n)
    (hM : ∀ n : ℕ, (fun ξ => c ξ (-((n : ℤ) + 1))) =ᵐ[μ] fun ξ => phaseM * a ξ n)
    (hMain : Summable (fun n : ℕ =>
      (1 + ((n : ℝ) + 1) * Real.pi) * ∫ ξ, ‖a ξ n‖ ∂μ)) :
    (∀ j : ℤ, Integrable (fun ξ => c ξ j) μ) ∧
    Summable (fun j : ℤ => (1 + Real.pi * |(j : ℝ)|) * ∫ ξ, ‖c ξ j‖ ∂μ) := by
  constructor
  · intro j
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact hIntZero
      | succ n =>
        rw [show Int.ofNat (n + 1) = (n : ℤ) + 1 from Int.natCast_succ n]
        exact ((hAPos n).const_mul phaseP).congr (hP n).symm
    | negSucc n =>
      rw [show Int.negSucc n = -((n : ℤ) + 1) by omega]
      exact ((hAPos n).const_mul phaseM).congr (hM n).symm
  · let B := fun j : ℤ => (1 + Real.pi * |(j : ℝ)|) * ∫ ξ, ‖c ξ j‖ ∂μ
    change Summable B
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor
    · apply (summable_nat_add_iff 1).mp
      apply (hMain.mul_left ‖phaseP‖).congr
      intro n
      change _ = B (Int.ofNat (n + 1))
      rw [show Int.ofNat (n + 1) = (n : ℤ) + 1 from Int.natCast_succ n]
      unfold B
      have hNorm : ∀ᵐ ξ ∂μ, ‖c ξ ((n : ℤ) + 1)‖ = ‖phaseP * a ξ n‖ :=
        (hP n).mono (fun ξ h => congrArg norm h)
      rw [integral_congr_ae hNorm]
      simp_rw [norm_mul]
      rw [integral_const_mul]
      push_cast
      rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      ring
    · apply (summable_nat_add_iff 1).mp
      apply (hMain.mul_left ‖phaseM‖).congr
      intro n
      change _ = B (-(Int.ofNat (n + 1)))
      rw [show Int.ofNat (n + 1) = (n : ℤ) + 1 from Int.natCast_succ n]
      unfold B
      have hNorm : ∀ᵐ ξ ∂μ, ‖c ξ (-((n : ℤ) + 1))‖ = ‖phaseM * a ξ n‖ :=
        (hM n).mono (fun ξ h => congrArg norm h)
      rw [integral_congr_ae hNorm]
      simp_rw [norm_mul]
      rw [integral_const_mul]
      push_cast
      rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      ring

set_option maxHeartbeats 2000000 in
/-- Every positive time of the continuous-layer Fourier evolution has
actual continuous Cartesian representatives that satisfy the free plate
conditions. Horizontal velocity and pressure have zero normal derivative.
Vertical velocity and temperature have zero value at both plates. -/
theorem rayleigh_continuous_cartesian_layer_plate_traces [Fact (0 < (2 : ℝ))]
    (Pr Ra : ℝ) (hPr : 0 < Pr) (v₀ : Fin 4 → RayleighContinuousLayer)
    (hComp : RayleighCompatibleLayerData v₀)
    (v : ℝ≥0 → Fin 5 → RayleighContinuousLayer)
    (V : X → ℤ → ℝ → Fin 5 → ℂ)
    (hEvolution : RayleighContinuousFourierEvolution Pr Ra v V)
    (hInit : ∀ i : Fin 4, v 0 i.castSucc = v₀ i) :
    ∀ (t : ℝ≥0), 0 < t → ∀ i : Fin 5,
      ∃ (u : X → Circle₂ → ℂ) (D : X → ℝ → ℂ),
        Continuous (fun w : X × Circle₂ => u w.1 w.2) ∧
        Continuous (fun w : X × ℝ => D w.1 w.2) ∧
        (∀ᵐ x ∂μ, ∀ᵐ z ∂ν, v t i x z = u x z) ∧
        (∀ x z, HasDerivAt (fun y : ℝ => u x (y : Circle₂)) (D x z) z) ∧
        (∀ x, if i = 2 ∨ i = 3 then u x (0 : ℝ) = 0 ∧ u x (1 : ℝ) = 0
          else D x 0 = 0 ∧ D x 1 = 0) := by
  classical
  obtain ⟨u₀, w, W, hW, hw₀, hCoeff⟩ :=
    rayleigh_continuous_fourier_layer_exists_with_coefficients Pr Ra hPr.le v₀ hComp
  obtain ⟨hState, hPressure⟩ :=
    rayleigh_continuous_fourier_layer_unique Pr Ra v w V W hEvolution hW
      (fun i => (hInit i).trans (hw₀ i).symm)
  intro t ht i
  have hEqual : v t i = w t i :=
    Fin.lastCases (motive := fun j : Fin 5 => v t j = w t j) (hPressure t ht) (hState t) i
  rw [hEqual]
  let F := Lp.fourierTransformₗᵢ X (ℓ²(ℕ, ℂ))
  let pack : RayleighContinuousFrequency → RayleighContinuousFibre :=
    fun q => rayleighPositivePack (fun k => F (u₀ k) q.1 q.2)
  have hPack : MemLp pack 2 rayleighContinuousSpectralMeasure :=
    rayleigh_continuous_physical_initial_pack_memLp u₀
  let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let c := fun ξ j => rayleighLayerCoefficient (w t i) ξ j
  let a := rayleighContinuousEvolvedPlateCoefficient Pr Ra (t : ℝ) pack
  have hFormula : ∀ᵐ ξ ∂μ,
      (c ξ 0 = if h : i.val < 2 then
        rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) ξ
          (rayleighLayerCoefficient (v₀ ⟨i.val, h.trans (by decide)⟩) ξ 0) else 0) ∧
      ∀ n : ℕ, c ξ ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * a (ξ,n) i ∧
        c ξ (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * a (ξ,n) i := by
    filter_upwards [hCoeff t] with ξ hξ
    simpa only [a, rayleighContinuousEvolvedPlateCoefficient, c, rayleighLayerCoefficient, F, pack, ρ] using hξ i
  have hInt (m : ℕ) : Integrable (fun q : RayleighContinuousFrequency =>
      ((((q.2 : ℝ) + 1) * Real.pi) ^ m : ℝ) • a q i) rayleighContinuousSpectralMeasure :=
    rayleigh_continuous_positive_plate_vertical_integrable Pr Ra (t : ℝ) hPr ht pack hPack m i
  have hIntProd (m : ℕ) := hInt m
  simp only [rayleighContinuousSpectralMeasure] at hIntProd
  have hSlice (m n : ℕ) : Integrable (fun ξ =>
      ((((n : ℝ) + 1) * Real.pi) ^ m : ℝ) • a (ξ,n) i) μ :=
    Measure.ae_count_iff.mp ((hIntProd m).prod_left_ae) n
  have hMom (m : ℕ) : Summable (fun n : ℕ =>
      (((n : ℝ) + 1) * Real.pi) ^ m * ∫ ξ, ‖a (ξ,n) i‖ ∂μ) := by
    have h := ((integrable_prod_iff' (hIntProd m).aestronglyMeasurable).mp (hIntProd m)).2
    apply (integrable_count_iff.mp h).congr
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun ξ => norm_nonneg _)]
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.pi_pos] :
      0 ≤ (((n : ℝ) + 1) * Real.pi) ^ m)]
    rw [integral_const_mul]
  have hAPos (n : ℕ) : Integrable (fun ξ => a (ξ,n) i) μ := by
    simpa only [pow_zero, one_smul] using hSlice 0 n
  have hIntZero : Integrable (fun ξ => c ξ 0) μ := by
    by_cases hi : i.val < 2
    · let j : Fin 4 := ⟨i.val, hi.trans (by decide)⟩
      obtain ⟨g, hQ⟩ := scalarZeroSectorProjection (v₀ j)
      let b := fun ξ => rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) ξ
        ((𝓕 g : Lp ℂ 2 μ) ξ)
      obtain ⟨E, hE, -, hDom⟩ :=
        rayleigh_continuous_transverse_zero_strip_envelope Pr (t : ℝ) hPr ht g 0
      have hB : Integrable b μ := scalarZeroSectorIntegrable _ _ (𝓕 g) hE (fun ξ => by
        change ‖rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) ξ
          ((Lp.fourierTransformₗᵢ X ℂ) g ξ)‖ ≤ E ξ
        simpa only [pow_zero, one_mul] using hDom _ le_rfl ξ)
      refine hB.congr ?_
      filter_upwards [hFormula, hQ] with ξ hξ hq
      rw [hξ.1, dite_eq_left hi]
      dsimp only [b]
      rw [hq]
    · refine (integrable_zero X ℂ μ).congr ?_
      filter_upwards [hFormula] with ξ hξ
      simp only [hξ.1, dite_eq_right hi, Pi.zero_apply]
  let phaseP := if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ
  let phaseM := if i = 2 ∨ i = 3 then Complex.I * ρ else ρ
  have hP (n : ℕ) : (fun ξ => c ξ ((n : ℤ) + 1)) =ᵐ[μ] fun ξ => phaseP * a (ξ,n) i :=
    hFormula.mono (fun ξ hξ => (hξ.2 n).1)
  have hM (n : ℕ) : (fun ξ => c ξ (-((n : ℤ) + 1))) =ᵐ[μ] fun ξ => phaseM * a (ξ,n) i :=
    hFormula.mono (fun ξ hξ => (hξ.2 n).2)
  have hMain : Summable (fun n : ℕ =>
      (1 + ((n : ℝ) + 1) * Real.pi) * ∫ ξ, ‖a (ξ,n) i‖ ∂μ) := by
    simpa only [pow_zero, pow_one, one_mul, add_mul] using (hMom 0).add (hMom 1)
  obtain ⟨hAllInt, hShift⟩ :=
    signedVerticalMoments c (fun ξ n => a (ξ,n) i) phaseP phaseM hIntZero hAPos hP hM hMain
  obtain ⟨u, D, hu, hD, hRep, hDiff, hOdd, hEven⟩ :=
    rayleigh_continuous_mixed_plate_traces (w t i) hAllInt hShift
  have hParity : ∀ᵐ ξ ∂μ, ∀ j : ℤ, c ξ (-j) = if i = 2 ∨ i = 3 then -c ξ j else c ξ j := by
    filter_upwards [hFormula] with ξ hξ
    intro j
    by_cases hi : i = 2 ∨ i = 3
    · rw [ite_eq_left hi]
      cases j with
      | ofNat n =>
        cases n with
        | zero =>
          change c ξ 0 = -c ξ 0
          have hNot : ¬i.val < 2 := by rcases hi with rfl | rfl <;> decide
          rw [hξ.1, dite_eq_right hNot, neg_zero]
        | succ n =>
          rw [show Int.ofNat (n + 1) = (n : ℤ) + 1 from Int.natCast_succ n]
          rw [(hξ.2 n).1, (hξ.2 n).2]
          simp [hi]
      | negSucc n =>
        rw [show Int.negSucc n = -((n : ℤ) + 1) by omega, neg_neg]
        rw [(hξ.2 n).1, (hξ.2 n).2]
        simp [hi]
    · rw [ite_eq_right hi]
      cases j with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n =>
          rw [show Int.ofNat (n + 1) = (n : ℤ) + 1 from Int.natCast_succ n]
          rw [(hξ.2 n).1, (hξ.2 n).2]
          simp [hi]
      | negSucc n =>
        rw [show Int.negSucc n = -((n : ℤ) + 1) by omega, neg_neg]
        rw [(hξ.2 n).1, (hξ.2 n).2]
        simp [hi]
  refine ⟨u, D, hu, hD, hRep, hDiff, fun x => ?_⟩
  split_ifs with hi
  · exact hOdd (hParity.mono fun ξ hξ j => by simpa only [ite_eq_left hi] using hξ j) x
  · exact hEven (hParity.mono fun ξ hξ j => by simpa only [ite_eq_right hi] using hξ j) x

end Coelestis.ContinuumMechanics
