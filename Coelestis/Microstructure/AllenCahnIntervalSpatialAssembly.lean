import Coelestis.Microstructure.AllenCahnIntervalTrace
import Coelestis.Microstructure.AllenCahnIntervalFrozenRemainder
import Coelestis.Microstructure.AllenCahnIntervalDirichletReconstruction
import Coelestis.Microstructure.AllenCahnIntervalAbsoluteSine
import Mathlib.Analysis.PSeries
import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Fixed-time classical spatial regularity of forced heat

At a positive time, freeze the source in the causal heat formula.
The frozen remainder and the heat-evolved frozen force both have
absolutely summable Fourier coordinates. If the source at that time
has a continuous real odd representative, the candidate spatial
second derivative therefore also has a continuous representative.
Its sine coefficients identify the profile with the classical
Dirichlet inverse.

The statement is fixed in time. It needs a half-Hölder forcing history
in Fourier `L²` and a continuous representative of the source at
the selected time. Joint continuity of the second spatial derivative,
the first time derivative, and initial-time compatibility remain
separate regularity arguments.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

local notation "heatDecay" => fun ell : ℝ => fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2

open private norm_damped_integral_le interval_fourier_norm_le from Coelestis.Microstructure.AllenCahnIntervalTrace

private theorem summable_norm_of_inverse_heat_decay (ell C : ℝ) (hEll : 0 < ell) (hC : 0 ≤ C)
    (c : ℤ → ℂ) (hZero : c 0 = 0)
    (hBound : ∀ k ≠ 0, ‖c k‖ ≤ C / heatDecay ell k) :
    Summable (fun k => ‖c k‖) := by
  have hBase : Summable (fun k : ℤ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have hSum := hBase.mul_left (C * ell ^ 2 / Real.pi ^ 2)
  apply hSum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  by_cases hk : k = 0
  · subst k
    simp [hZero]
  · refine (hBound k hk).trans_eq ?_
    dsimp only
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    field_simp [hkR, hEll.ne', Real.pi_ne_zero] <;> ring

private theorem heat_decay_even (ell : ℝ) (k : ℤ) : heatDecay ell (-k) = heatDecay ell k := by
  dsimp only
  push_cast
  ring

private theorem circle_fourier_coeff_sub (U V : C(AddCircle (2 : ℝ), ℂ)) (k : ℤ) :
    AddCircle.fourierCoeff (U - V) k = AddCircle.fourierCoeff U k - AddCircle.fourierCoeff V k := by
  unfold AddCircle.fourierCoeff
  simp only [ContinuousMap.sub_apply, smul_sub]
  exact integral_sub
    (((AddCircle.fourier (-k)).continuous.smul U.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((AddCircle.fourier (-k)).continuous.smul V.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

private theorem coefficient_of_continuous_l2 (U : C(AddCircle (2 : ℝ), ℂ)) (k : ℤ) :
    allenCahnIntervalFourier (ContinuousMap.toLp 2 haarAddCircle ℂ U) k = AddCircle.fourierCoeff U k := by
  unfold allenCahnIntervalFourier
  rw [AddCircle.fourierBasis_repr,
    AddCircle.fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle U)]

set_option maxHeartbeats 2200000 in
/-- A continuous real odd source at a positive time gives a classical
second spatial derivative of the forced interval profile at that time. -/
theorem allenCahn_interval_duhamel_spatial_c2 (ell T B t : ℝ) (hEll : 0 < ell)
    (hB : 0 ≤ B) (ht : t ∈ Ioc 0 T)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hOdd : ∀ s ∈ Icc 0 T, ∀ k,
      allenCahnIntervalFourier (g s) (-k) = -allenCahnIntervalFourier (g s) k)
    (hReal : ∀ s ∈ Icc 0 T, ∀ k,
      conj (allenCahnIntervalFourier (g s) k) = -allenCahnIntervalFourier (g s) k)
    (hHolder : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, s ≤ r → ‖g s - g r‖ ≤ B * Real.sqrt (r - s))
    (G : C(AddCircle (2 : ℝ), ℂ))
    (hG : ContinuousMap.toLp 2 haarAddCircle ℂ G = g t)
    (hGOdd : ∀ x, G (-x) = -G x) (hGReal : ∀ x, (G x).im = 0) :
    ∃ U J : C(AddCircle (2 : ℝ), ℂ),
      ContinuousMap.toLp 2 haarAddCircle ℂ U = allenCahnIntervalDuhamel ell g t ∧
      (∀ k, AddCircle.fourierCoeff J k =
        -(heatDecay ell k : ℂ) * allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k) ∧
      (∀ x, (U x).im = 0 ∧ (J x).im = 0) ∧
      ContDiffOn ℝ 2 (fun x : ℝ => (U (x : AddCircle (2 : ℝ))).re) (Icc 0 1) ∧
      EqOn (deriv (deriv (fun x : ℝ => (U (x : AddCircle (2 : ℝ))).re)))
        (fun x : ℝ => ell ^ 2 * (J (x : AddCircle (2 : ℝ))).re) (Ioo 0 1) := by
  let D := allenCahnIntervalDuhamel ell g t
  let cD := allenCahnIntervalFourier D
  let cG := allenCahnIntervalFourier (g t)
  let cS := fun k : ℤ => (Real.exp (-heatDecay ell k * t) : ℂ) * cG k
  let cR := fun k : ℤ =>
    ∫ s in (0 : ℝ)..t, (heatDecay ell k : ℂ) * (Real.exp (-heatDecay ell k * (t - s)) : ℂ) *
      (allenCahnIntervalFourier (g s) k - cG k)
  let A := AddCircle (2 : ℝ)
  have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hDT := allenCahn_interval_duhamel_odd_real ell t ht.1.le g hg
    (fun s hs => hOdd s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hReal s ⟨hs.1, hs.2.trans ht.2⟩)
  have hDZero : cD 0 = 0 := CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using (hDT 0).1)
  have hGZero : cG 0 = 0 := CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using hOdd t htI 0)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (g t)).trans (hC t htI)
  have hDecayPos (k : ℤ) (hk : k ≠ 0) : 0 < heatDecay ell k := by
    apply sq_pos_of_ne_zero
    exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) hEll.ne'
  have hDSum : Summable (fun k => ‖cD k‖) := by
    apply summable_norm_of_inverse_heat_decay ell C hEll hC0 cD hDZero
    intro k hk
    change ‖allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k‖ ≤ _
    rw [allenCahn_interval_duhamel_mode ell t ht.1.le g hg k]
    exact norm_damped_integral_le _ t C (hDecayPos k hk) ht.1.le hC0
      (fun s => allenCahnIntervalFourier (g s) k)
      (fun s hs => (interval_fourier_norm_le (g s) k).trans (hC s ⟨hs.1, hs.2.trans ht.2⟩))
  have hSSum : Summable (fun k => ‖cS k‖) := by
    apply summable_norm_of_inverse_heat_decay ell (C / t) hEll (div_nonneg hC0 ht.1.le) cS
    · change (Real.exp (-heatDecay ell 0 * t) : ℂ) * cG 0 = 0
      rw [hGZero, mul_zero]
    · intro k hk
      let decayK := heatDecay ell k
      have hDecayK : 0 < decayK := hDecayPos k hk
      have hPos : 0 < decayK * t := mul_pos hDecayK ht.1
      have hExp : Real.exp (-(decayK * t)) ≤ 1 / (decayK * t) := by
        apply (le_div_iff₀ hPos).mpr
        calc
          _ ≤ Real.exp (-(decayK * t)) * Real.exp (decayK * t) :=
            mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (decayK * t)]) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      change ‖(Real.exp (-decayK * t) : ℂ) * cG k‖ ≤ C / t / decayK
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
      calc
        _ ≤ (1 / (decayK * t)) * C := mul_le_mul hExp ((interval_fourier_norm_le (g t) k).trans
          (hC t htI)) (norm_nonneg _) (by positivity)
        _ = _ := by field_simp [hDecayK.ne', ht.1.ne'] <;> ring
  obtain ⟨K, _, hRem⟩ := allenCahn_interval_frozen_remainder_sum_le ell T B hEll hB g hg hHolder
  have hRSum : Summable (fun k => ‖cR k‖) := (hRem t htI).1
  have hGOddCoeff (k : ℤ) : cG (-k) = -cG k := hOdd t htI k
  have hGConj (k : ℤ) : conj (cG k) = -cG k := hReal t htI k
  have hDOdd (k : ℤ) : cD (-k) = -cD k := (hDT k).1
  have hDConj (k : ℤ) : conj (cD k) = -cD k := (hDT k).2
  have hFrozen (k : ℤ) : (heatDecay ell k : ℂ) * cD k = cG k - cS k + cR k := by
    have h := allenCahn_interval_duhamel_frozen_mode ell t ht.1.le g hg k
    change (heatDecay ell k : ℂ) * cD k =
      (1 - (Real.exp (-heatDecay ell k * t) : ℂ)) * cG k + cR k at h
    rw [h]
    unfold cS
    ring
  have hRForm (k : ℤ) : cR k = (heatDecay ell k : ℂ) * cD k - (cG k - cS k) :=
    eq_sub_of_add_eq' (hFrozen k).symm
  have hSOdd (k : ℤ) : cS (-k) = -cS k := by
    change (Real.exp (-heatDecay ell (-k) * t) : ℂ) * cG (-k) =
      -((Real.exp (-heatDecay ell k * t) : ℂ) * cG k)
    rw [heat_decay_even, hGOddCoeff k, mul_neg]
  have hSReal (k : ℤ) : conj (cS k) = -cS k := by
    change conj ((Real.exp (-heatDecay ell k * t) : ℂ) * cG k) =
      -((Real.exp (-heatDecay ell k * t) : ℂ) * cG k)
    rw [map_mul, Complex.conj_ofReal, hGConj k, mul_neg]
  have hROdd (k : ℤ) : cR (-k) = -cR k := by
    rw [hRForm (-k), hRForm k, heat_decay_even, hDOdd k, hSOdd k, hGOddCoeff k]
    ring
  have hRReal (k : ℤ) : conj (cR k) = -cR k := by
    rw [hRForm k, map_sub, map_mul, Complex.conj_ofReal, hDConj k, map_sub,
      hGConj k, hSReal k]
    ring
  obtain ⟨U, hUC, hUOdd, hUReal⟩ := allenCahn_interval_absolute_sine_reconstruction cD hDSum
    (fun k => (hDT k).1) (fun k => (hDT k).2)
  obtain ⟨Q, hQC, hQOdd, hQReal⟩ := allenCahn_interval_absolute_sine_reconstruction cS hSSum hSOdd hSReal
  obtain ⟨W, hWC, hWOdd, hWReal⟩ := allenCahn_interval_absolute_sine_reconstruction cR hRSum hROdd hRReal
  let J : C(A, ℂ) := Q - G - W
  have hGCoef (k : ℤ) : AddCircle.fourierCoeff G k = cG k := by
    rw [← coefficient_of_continuous_l2 G k, hG]
  have hJCoef (k : ℤ) : AddCircle.fourierCoeff J k = -(heatDecay ell k : ℂ) * cD k := by
    change AddCircle.fourierCoeff (Q - G - W) k = _
    rw [circle_fourier_coeff_sub, circle_fourier_coeff_sub, congrFun hQC k, hGCoef k,
      congrFun hWC k, hRForm k]
    ring
  have hJOdd (x : A) : J (-x) = -J x := by
    change Q (-x) - G (-x) - W (-x) = -(Q x - G x - W x)
    rw [hQOdd, hGOdd, hWOdd]
    ring
  have hJReal (x : A) : (J x).im = 0 := by
    change (Q x - G x - W x).im = 0
    simp only [Complex.sub_im, hQReal, hGReal, hWReal, sub_self]
  have hUL2 : ContinuousMap.toLp 2 haarAddCircle ℂ U = D := by
    apply AddCircle.fourierBasis.repr.injective
    ext k
    change allenCahnIntervalFourier (ContinuousMap.toLp 2 haarAddCircle ℂ U) k = cD k
    rw [coefficient_of_continuous_l2, congrFun hUC k]
  let u := fun x : ℝ => (U (x : A)).re
  let j := fun x : ℝ => (J (x : A)).re
  let rhs := fun x : ℝ => ell ^ 2 * j x
  have hu : Continuous u := Complex.continuous_re.comp (U.continuous.comp (AddCircle.continuous_mk' 2))
  have hj : Continuous j := Complex.continuous_re.comp (J.continuous.comp (AddCircle.continuous_mk' 2))
  have hRhs : Continuous rhs := continuous_const.mul hj
  have hUZero : u 0 = 0 := by
    have h : U 0 = 0 := CharZero.eq_neg_self_iff.mp (by simpa only [neg_zero] using hUOdd 0)
    change (U 0).re = 0
    rw [h, Complex.zero_re]
  have hUOne : u 1 = 0 := by
    have hNeg : -((1 : ℝ) : A) = ((1 : ℝ) : A) := by
      change ((-1 : ℝ) : A) = ((1 : ℝ) : A)
      simpa only [show (-1 : ℝ) + 2 = 1 by norm_num] using (AddCircle.coe_add_period (2 : ℝ) (-1)).symm
    have h := hUOdd ((1 : ℝ) : A)
    rw [hNeg] at h
    change (U ((1 : ℝ) : A)).re = 0
    rw [CharZero.eq_neg_self_iff.mp h, Complex.zero_re]
  have hMode (k : ℤ) :
      ((k : ℝ) * Real.pi) ^ 2 * (∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)) =
        -(∫ x in (0 : ℝ)..1, rhs x * Real.sin ((k : ℝ) * Real.pi * x)) := by
    let mU := ∫ x in (0 : ℝ)..1, u x * Real.sin ((k : ℝ) * Real.pi * x)
    let mJ := ∫ x in (0 : ℝ)..1, j x * Real.sin ((k : ℝ) * Real.pi * x)
    have he := hJCoef k
    rw [← congrFun hUC k, allenCahn_interval_real_odd_sine_moment U hUOdd hUReal,
      allenCahn_interval_real_odd_sine_moment J hJOdd hJReal] at he
    let d : ℝ := heatDecay ell k
    change -Complex.I * (mJ : ℂ) = -(d : ℂ) * (-Complex.I * (mU : ℂ)) at he
    have hIm := congrArg Complex.im he
    have hImJ : (-Complex.I * (mJ : ℂ)).im = -mJ := by
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add, neg_mul, one_mul]
    have hImU : (-(d : ℂ) * (-Complex.I * (mU : ℂ))).im = d * mU := by
      simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, zero_add, add_zero,
        neg_mul, mul_neg, one_mul, neg_neg]
    have hSign : heatDecay ell k * mU = -mJ := by
      change d * mU = -mJ
      change (-Complex.I * (mJ : ℂ)).im = (-(d : ℂ) * (-Complex.I * (mU : ℂ))).im at hIm
      rw [hImJ, hImU] at hIm
      exact hIm.symm
    have hRhsMoment : (∫ x in (0 : ℝ)..1, rhs x * Real.sin ((k : ℝ) * Real.pi * x)) = ell ^ 2 * mJ := by
      unfold mJ
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      change (ell ^ 2 * j x) * _ = ell ^ 2 * (j x * _)
      ring
    rw [hRhsMoment]
    change ((k : ℝ) * Real.pi) ^ 2 * mU = -(ell ^ 2 * mJ)
    calc
      _ = ell ^ 2 * (heatDecay ell k * mU) := by
        dsimp only
        field_simp [hEll.ne'] <;> ring
      _ = _ := by rw [hSign, mul_neg]
  obtain ⟨_, hC2, hSecond⟩ := allenCahn_unit_dirichlet_reconstruct u rhs hu.continuousOn hUZero hUOne
    hRhs hMode
  exact ⟨U, J, hUL2, hJCoef, fun x => ⟨hUReal x, hJReal x⟩, hC2, hSecond⟩

end Coelestis.Microstructure
