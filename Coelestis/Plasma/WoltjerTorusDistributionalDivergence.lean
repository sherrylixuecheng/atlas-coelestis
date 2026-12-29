import Coelestis.Plasma.WoltjerTorusGalerkinExpansion
import ForMathlib.Analysis.Fourier.TorusContinuous

/-!
# Weak divergence implies Fourier solenoidality on the unit torus (PL-12)

A real Haar-L² field is pulled back to its periodic Cartesian unit cell.
If it pairs to zero against gradients of all real periodic smooth test
functions, its complex Fourier coefficients are transverse. The proof
uses the cosine and sine of each integer Fourier phase as test functions.
The harmonic coefficient is unconstrained by the divergence condition.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Set LerayHopf
open scoped ContDiff

namespace Coelestis.Plasma

local notation "Point" => (Fin 3 → ℝ)
local notation "Frequency" => (Fin 3 → ℤ)
local notation "cellMeasure" => (volume.restrict (Icc (0 : Point) 1))
local notation "quotientMap" => (fun (x : Point) (i : Fin 3) => (x i : UnitAddCircle))

/-- Distributional vanishing of divergence, tested by the integrated
gradient pairing on the periodic unit cell. -/
def woltjerWeakDivergenceFree (B : Point → Point) : Prop :=
  ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → TorusPeriodic φ →
    torusIntegral (fun x => B x ⬝ᵥ torusGrad φ x) = 0

private noncomputable def phase (m : Frequency) (x : Point) : ℝ :=
  woltjerWaveVector m ⬝ᵥ x

private theorem phase_contDiff (m : Frequency) : ContDiff ℝ ∞ (phase m) := by
  unfold phase dotProduct
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff

private theorem sin_cos_gradient (m : Frequency) (x : Point) (i : Fin 3) :
    torusGrad (fun y => Real.sin (phase m y)) x i =
        woltjerWaveVector m i * Real.cos (phase m x) ∧
      torusGrad (fun y => Real.cos (phase m y)) x i =
        -woltjerWaveVector m i * Real.sin (phase m x) := by
  let L : Point →L[ℝ] ℝ :=
    ∑ j, woltjerWaveVector m j • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 3 => ℝ) j
  have hD : HasFDerivAt (phase m) L x := by
    unfold phase dotProduct L
    exact HasFDerivAt.fun_sum fun j _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt).const_mul _
  have hL : L (Pi.single i 1) = woltjerWaveVector m i := by simp [L, Pi.single_apply]
  constructor
  · rw [torusGrad, torusPartial, hD.sin.fderiv, smul_apply, hL, smul_eq_mul, mul_comm]
  · rw [torusGrad, torusPartial, hD.cos.fderiv, smul_apply, hL, smul_eq_mul]
    ring

private theorem phase_shift (m : Frequency) (i : Fin 3) (x : Point) :
    phase m (x + Pi.single i 1) = phase m x + (m i : ℝ) * (2 * Real.pi) := by
  rw [phase, dotProduct_add, dotProduct_single_one]
  rfl

private theorem negative_character_on_cell (m : Frequency) (x : Point) :
    UnitAddTorus.mFourier (-m) (quotientMap x) =
      Complex.exp (((-phase m x : ℝ) : ℂ) * Complex.I) := by
  rw [ForMathlib.mFourier_apply_coe]
  congr 1
  simp only [phase, woltjerWaveVector, dotProduct, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat,
    Pi.neg_apply, Int.cast_neg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem cell_coefficients (u : L2VF) (m : Frequency) (i : Fin 3) :
    let c := mFourierCoeff3 (L2VF_projComponentC i u) m
    let cCos := fun x => Real.cos (phase m x) * u (quotientMap x) i
    let cSin := fun x => Real.sin (phase m x) * u (quotientMap x) i
    Integrable cCos cellMeasure ∧ Integrable cSin cellMeasure ∧
      c.re = ∫ x, cCos x ∂cellMeasure ∧ c.im = -(∫ x, cSin x ∂cellMeasure) := by
  let g := fun t : Torus3 => UnitAddTorus.mFourier (-m) t * (u t i : ℂ)
  let : IsFiniteMeasure haarTorus3 := by
    unfold haarTorus3
    infer_instance
  have hLp : Integrable (L2VF_projComponentC i u) haarTorus3 :=
    (Lp.memLp _).integrable (by norm_num)
  have hInt' : Integrable (fun t => UnitAddTorus.mFourier (-m) t * L2VF_projComponentC i u t)
      haarTorus3 := by
    apply hLp.bdd_mul ((UnitAddTorus.mFourier (-m)).continuous.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun t => by
      simpa only [UnitAddTorus.mFourier_norm] using
        ((UnitAddTorus.mFourier (-m)).norm_coe_le_norm t)
  have hAE : (fun t => UnitAddTorus.mFourier (-m) t * L2VF_projComponentC i u t) =ᵐ[haarTorus3] g := by
    filter_upwards [woltjer_l2vf_projComponentC_ae i u] with t ht
    simp only [g, ht]
  have hInt : Integrable g haarTorus3 := hInt'.congr hAE
  let hMap := woltjer_unit_cube_quotient_measurePreserving
  have hCellInt : Integrable (g ∘ quotientMap) cellMeasure :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hInt).comp_measurePreserving hMap)
  have hMapInt : (∫ t, g t ∂haarTorus3) = ∫ x, g (quotientMap x) ∂cellMeasure := by
    have hg : AEStronglyMeasurable g (Measure.map quotientMap cellMeasure) := by
      rw [hMap.map_eq]
      exact hInt.aestronglyMeasurable
    have h := integral_map hMap.measurable.aemeasurable hg
    rwa [hMap.map_eq] at h
  have hIntegral : mFourierCoeff3 (L2VF_projComponentC i u) m =
      ∫ x, g (quotientMap x) ∂cellMeasure := by
    calc
      _ = ∫ t, UnitAddTorus.mFourier (-m) t • L2VF_projComponentC i u t ∂haarTorus3 :=
        UnitAddTorus.mFourierBasis_repr (d := Fin 3) _ _
      _ = ∫ t, g t ∂haarTorus3 :=
        integral_congr_ae (by simpa only [smul_eq_mul] using hAE)
      _ = _ := hMapInt
  have hRe (x : Point) : (g (quotientMap x)).re =
      Real.cos (phase m x) * u (quotientMap x) i := by
    simp only [g, negative_character_on_cell, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hIm (x : Point) : (g (quotientMap x)).im =
      -(Real.sin (phase m x) * u (quotientMap x) i) := by
    simp only [g, negative_character_on_cell, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_mul]
  have hIntRe : Integrable (fun x => (g (quotientMap x)).re) cellMeasure := hCellInt.re
  have hIntNegIm : Integrable (fun x => -(g (quotientMap x)).im) cellMeasure := hCellInt.im.neg
  have hIntegralRe : (∫ x, (g (quotientMap x)).re ∂cellMeasure) =
      (∫ x, g (quotientMap x) ∂cellMeasure).re := integral_re hCellInt
  have hIntegralIm : (∫ x, (g (quotientMap x)).im ∂cellMeasure) =
      (∫ x, g (quotientMap x) ∂cellMeasure).im := integral_im hCellInt
  dsimp only
  constructor
  · simpa only [hRe] using hIntRe
  constructor
  · simpa only [hIm, neg_neg] using hIntNegIm
  constructor
  · rw [hIntegral, ← hIntegralRe]
    simp only [hRe]
  · rw [hIntegral, ← hIntegralIm]
    simp only [hIm, integral_neg]

/-- Weak physical divergence zero implies the Leray–Hopf Fourier
solenoidality condition for a real unit-torus L² field. -/
theorem woltjer_torus_divFreeL2_of_weak_divergence (u : L2VF)
    (hWeak : woltjerWeakDivergenceFree (fun x i => u (quotientMap x) i)) :
    DivFreeL2 u := by
  intro m
  have hCos (i : Fin 3) := (cell_coefficients u m i).1
  have hSin (i : Fin 3) := (cell_coefficients u m i).2.1
  have hRe (i : Fin 3) := (cell_coefficients u m i).2.2.1
  have hIm (i : Fin 3) := (cell_coefficients u m i).2.2.2
  have hWeighted (φ : Point → ℝ) (a : Point → ℝ)
      (hInt : ∀ i, Integrable (fun x => a x * u (quotientMap x) i) cellMeasure)
      (hGrad : ∀ x i, torusGrad φ x i = woltjerWaveVector m i * a x) :
      torusIntegral (fun x => (fun i => u (quotientMap x) i) ⬝ᵥ torusGrad φ x) =
        (2 * Real.pi) * ∑ i, (m i : ℝ) * (∫ x, a x * u (quotientMap x) i ∂cellMeasure) := by
    rw [torusIntegral, Finset.mul_sum]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ (fun i _ => ((hInt i).const_mul _).const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [hGrad, woltjerWaveVector]
    ring
  have hCosWeak := hWeak (fun x => Real.sin (phase m x)) (phase_contDiff m).sin
    (fun i x => by dsimp only; rw [phase_shift, Real.sin_add_int_mul_two_pi])
  have hSinWeak := hWeak (fun x => Real.cos (phase m x)) (phase_contDiff m).cos
    (fun i x => by dsimp only; rw [phase_shift, Real.cos_add_int_mul_two_pi])
  rw [hWeighted _ _ hCos (fun x i => (sin_cos_gradient m x i).1)] at hCosWeak
  have hNegInt (i : Fin 3) :
      Integrable (fun x => -Real.sin (phase m x) * u (quotientMap x) i) cellMeasure := by
    have hNeg : Integrable (fun x => -(Real.sin (phase m x) * u (quotientMap x) i))
        cellMeasure := (hSin i).neg
    simpa only [neg_mul] using hNeg
  have hNegGrad (x : Point) (i : Fin 3) :
      torusGrad (fun y => Real.cos (phase m y)) x i =
        woltjerWaveVector m i * -Real.sin (phase m x) := by
    rw [(sin_cos_gradient m x i).2, neg_mul, mul_neg]
  rw [hWeighted _ _ hNegInt hNegGrad] at hSinWeak
  simp only [neg_mul, integral_neg] at hSinWeak
  have hNonzero : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.zero_re, hRe]
    exact (mul_eq_zero.mp hCosWeak).resolve_left hNonzero
  · simp only [Complex.im_sum, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im, hIm]
    exact (mul_eq_zero.mp hSinWeak).resolve_left hNonzero

end Coelestis.Plasma
