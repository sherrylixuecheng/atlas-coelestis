import Coelestis.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MK-14 · A continuous zero-trace representative for forced interval heat

Time integration of heat damping gives each nonzero forced Fourier
mode an inverse-eigenvalue bound. The eigenvalues grow quadratically,
so the paired real sine series converges uniformly in time and
space. This continuous representative agrees with the causal Fourier
`L²` trajectory. It has zero values at both interval endpoints and
at the initial time.

This proves a continuous trace for continuous `L²` forcing on a
compact time interval. Classical spatial and temporal derivatives of
the forced solution remain a separate regularity question.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries PDE.Representations
open scoped ENNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

private theorem norm_damped_integral_le (decay t C : ℝ) (hDecay : 0 < decay) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (f : ℝ → ℂ) (hF : ∀ s ∈ Icc 0 t, ‖f s‖ ≤ C) :
    ‖∫ s in (0 : ℝ)..t, (Real.exp (-decay * (t - s)) : ℂ) * f s‖ ≤ C / decay := by
  let B := fun s : ℝ => C * Real.exp (-decay * (t - s))
  have hB : Continuous B := by unfold B; fun_prop
  have hint : IntervalIntegrable B volume 0 t := hB.intervalIntegrable 0 t
  have hNorm : ‖∫ s in (0 : ℝ)..t, (Real.exp (-decay * (t - s)) : ℂ) * f s‖ ≤
      ∫ s in (0 : ℝ)..t, B s := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht _ hint
    filter_upwards with s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    unfold B
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hF s ⟨hs.1.le, hs.2⟩) (Real.exp_pos _).le
  have hDeriv (s : ℝ) :
      HasDerivAt (fun r : ℝ => C / decay * Real.exp (-decay * (t - r))) (B s) s := by
    have hAffine : HasDerivAt (fun r : ℝ => -decay * (t - r)) decay s := by
      simpa using (((hasDerivAt_id' s).const_sub t).const_mul (-decay))
    refine (hAffine.exp.const_mul (C / decay)).congr_deriv ?_
    unfold B
    field_simp [hDecay.ne'] <;> ring
  have hIntegral : (∫ s in (0 : ℝ)..t, B s) =
      C / decay * Real.exp (-decay * (t - t)) - C / decay * Real.exp (-decay * (t - 0)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s) hint
  refine hNorm.trans ?_
  rw [hIntegral, sub_self, mul_zero, Real.exp_zero, mul_one]
  exact sub_le_self _ (mul_nonneg (div_nonneg hC hDecay.le) (Real.exp_pos _).le)

private theorem interval_fourier_norm_le (f : AllenCahnIntervalL2) (k : ℤ) :
    ‖allenCahnIntervalFourier f k‖ ≤ ‖f‖ := by
  simpa only [allenCahnIntervalFourier, AddCircle.fourierBasis.repr.norm_map] using
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (AddCircle.fourierBasis.repr f) k

private theorem interval_fourier_continuous (k : ℤ) : Continuous
    (fun v : AllenCahnIntervalL2 => allenCahnIntervalFourier v k) := by
  let c : AllenCahnIntervalL2 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp
      AddCircle.fourierBasis.repr.toLinearIsometry.toContinuousLinearMap
  exact c.continuous

private theorem interval_sinePair_hasSum (f : AllenCahnIntervalL2)
    (hOdd : ∀ k, allenCahnIntervalFourier f (-k) = -allenCahnIntervalFourier f k) :
    HasSum (fun n => ((2 : ℂ) * Complex.I * allenCahnIntervalFourier f (n.succ : ℤ)) •
      sineL2Mode n) f := by
  have hZero : AddCircle.fourierBasis.repr f (0 : ℤ) = 0 := by
    apply CharZero.eq_neg_self_iff.mp
    simpa only [neg_zero, allenCahnIntervalFourier] using hOdd 0
  have h := (hasSum_nat_add_iff' 1).mpr
    (HilbertBasis.hasSum_repr AddCircle.fourierBasis f).nat_add_neg
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, hZero, zero_smul, add_zero, sub_zero] at h
  convert h using 1
  funext n
  let k : ℤ := n.succ
  let c := allenCahnIntervalFourier f k
  change ((2 : ℂ) * Complex.I * c) • sineL2Mode n =
    c • AddCircle.fourierBasis k + allenCahnIntervalFourier f (-k) • AddCircle.fourierBasis (-k)
  rw [sineL2Mode_eq, hOdd k, smul_smul]
  have hScalar : (2 * Complex.I * c) * (-Complex.I / 2) = c := by
    calc
      _ = -(Complex.I * Complex.I) * c := by ring
      _ = c := by simp [Complex.I_mul_I]
  rw [hScalar, smul_sub, sub_eq_add_neg, neg_smul]

private theorem interval_sineCircleMode_im (n : ℕ) (x : AddCircle (2 : ℝ)) :
    (sineCircleMode n x).im = 0 := by
  induction x using QuotientAddGroup.induction_on
  rw [sineCircleMode_coe]
  exact Complex.ofReal_im _

set_option maxHeartbeats 1800000 in
/-- The causal trajectory has a jointly continuous real-valued sine
representative, with zero Dirichlet and initial traces. -/
theorem allenCahn_interval_duhamel_continuous_trace (ell T : ℝ)
    (hEll : 0 < ell) (hT : 0 ≤ T) (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hOdd : ∀ s ∈ Icc 0 T, ∀ k,
      allenCahnIntervalFourier (g s) (-k) = -allenCahnIntervalFourier (g s) k)
    (hReal : ∀ s ∈ Icc 0 T, ∀ k,
      conj (allenCahnIntervalFourier (g s) k) = -allenCahnIntervalFourier (g s) k) :
    ∃ U : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ),
      (∀ t x, (U (t, x)).im = 0) ∧
      (∀ t, U (t, ((0 : ℝ) : AddCircle (2 : ℝ))) = 0 ∧
        U (t, ((1 : ℝ) : AddCircle (2 : ℝ))) = 0) ∧
      (∀ x, U (⟨0, ⟨le_rfl, hT⟩⟩, x) = 0) ∧
      ∀ t, ContinuousMap.toLp 2 haarAddCircle ℂ
        (U.comp ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩) =
        allenCahnIntervalDuhamel ell g t := by
  obtain ⟨C, hGC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hg.continuousOn
  have hC : 0 ≤ C := (norm_nonneg (g 0)).trans (hGC 0 ⟨le_rfl, hT⟩)
  let D := allenCahnIntervalDuhamel ell g
  let X := Icc (0 : ℝ) T
  let B := AddCircle (2 : ℝ)
  let β (n : ℕ) (t : X) := (2 : ℂ) * Complex.I * allenCahnIntervalFourier (D (t : ℝ)) (n.succ : ℤ)
  have hD : Continuous (fun t : X => D (t : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp (allenCahn_interval_duhamel_continuous ell T g hg).1
  have hβ (n : ℕ) : Continuous (β n) :=
    continuous_const.mul ((interval_fourier_continuous (n.succ : ℤ)).comp hD)
  let mode (n : ℕ) : C(X × B, ℂ) :=
    ⟨fun p => β n p.1 * sineCircleMode n p.2,
      ((hβ n).comp continuous_fst).mul ((sineCircleMode n).continuous.comp continuous_snd)⟩
  let major (n : ℕ) := (2 * C * ell ^ 2 / Real.pi ^ 2) * (1 / (n.succ : ℝ) ^ 2)
  have hMajNonneg (n : ℕ) : 0 ≤ major n := by unfold major; positivity
  have hMajSum : Summable major := by
    have hS : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    have hShift := (summable_nat_add_iff 1).mpr hS
    simpa only [major, Nat.succ_eq_add_one] using hShift.mul_left (2 * C * ell ^ 2 / Real.pi ^ 2)
  have hModeNorm (n : ℕ) : ‖mode n‖ ≤ major n := by
    apply (ContinuousMap.norm_le _ (hMajNonneg n)).mpr
    intro p
    let k : ℤ := n.succ
    let decay := ((k : ℝ) * Real.pi / ell) ^ 2
    have hk : 0 < (k : ℝ) := by unfold k; exact_mod_cast Nat.succ_pos n
    have hDecay : 0 < decay := by unfold decay; positivity
    have hCoef : ‖allenCahnIntervalFourier (D (p.1 : ℝ)) k‖ ≤ C / decay := by
      rw [show D (p.1 : ℝ) = allenCahnIntervalDuhamel ell g (p.1 : ℝ) from rfl,
        allenCahn_interval_duhamel_mode ell _ p.1.property.1 g hg k]
      exact norm_damped_integral_le decay (p.1 : ℝ) C hDecay p.1.property.1 hC
        (fun s => allenCahnIntervalFourier (g s) k)
        (fun s hs => (interval_fourier_norm_le (g s) k).trans
          (hGC s ⟨hs.1, hs.2.trans p.1.property.2⟩))
    have hScalar : ‖β n p.1‖ ≤ 2 * (C / decay) := by
      unfold β
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
      exact mul_le_mul_of_nonneg_left hCoef (by norm_num)
    change ‖β n p.1 * sineCircleMode n p.2‖ ≤ major n
    rw [norm_mul]
    calc
      _ ≤ ‖β n p.1‖ :=
        mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm _ _).trans
          (norm_sineCircleMode_le n))
      _ ≤ 2 * (C / decay) := hScalar
      _ = major n := by
        dsimp only [decay, k, major]
        simp only [Int.cast_natCast]
        have hN : (n.succ : ℝ) ≠ 0 := by positivity
        field_simp [hEll.ne', hN, Real.pi_ne_zero]
        <;> ring
  have hS : Summable mode := hMajSum.of_norm_bounded hModeNorm
  let U : C(X × B, ℂ) := ∑' n, mode n
  have hEval (t : X) (x : B) :
      HasSum (fun n => β n t * sineCircleMode n x) (U (t, x)) :=
    (ContinuousMap.evalCLM ℂ (t, x)).hasSum hS.hasSum
  have hCompat (t : X) := allenCahn_interval_duhamel_odd_real ell (t : ℝ) t.property.1 g hg
    (fun s hs => hOdd s ⟨hs.1, hs.2.trans t.property.2⟩)
    (fun s hs => hReal s ⟨hs.1, hs.2.trans t.property.2⟩)
  have hβReal (n : ℕ) (t : X) : (β n t).im = 0 := by
    have h := congrArg Complex.re ((hCompat t (n.succ : ℤ)).2)
    simp only [Complex.conj_re, Complex.neg_re] at h
    have hRe : (allenCahnIntervalFourier (D (t : ℝ)) (n.succ : ℤ)).re = 0 := by
      change _ = -_ at h
      linarith
    have hRe' : (allenCahnIntervalFourier (D (t : ℝ)) ((n : ℤ) + 1)).re = 0 := by
      simpa only [Nat.cast_succ] using hRe
    simp [β, Complex.mul_im, Complex.mul_re, hRe']
  have hEndpointZero (n : ℕ) : sineCircleMode n ((0 : ℝ) : B) = 0 := by
    rw [sineCircleMode_coe]
    simp [intervalDirichletSineMode]
  have hEndpointOne (n : ℕ) : sineCircleMode n ((1 : ℝ) : B) = 0 := by
    rw [sineCircleMode_coe, intervalDirichletSineMode, mul_one, Real.sin_nat_mul_pi,
      Complex.ofReal_zero]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro t x
    have h := Complex.imCLM.hasSum (hEval t x)
    change HasSum (fun n => (β n t * sineCircleMode n x).im) (U (t, x)).im at h
    rw [← h.tsum_eq]
    simp [Complex.mul_im, hβReal, interval_sineCircleMode_im]
  · intro t
    constructor
    · rw [← (hEval t ((0 : ℝ) : B)).tsum_eq]
      simp only [hEndpointZero, mul_zero, tsum_zero]
    · rw [← (hEval t ((1 : ℝ) : B)).tsum_eq]
      simp only [hEndpointOne, mul_zero, tsum_zero]
  · intro x
    let t₀ : X := ⟨0, ⟨le_rfl, hT⟩⟩
    change U (t₀, x) = 0
    rw [← (hEval t₀ x).tsum_eq]
    have hD0 : D 0 = 0 := (allenCahn_interval_duhamel_continuous ell T g hg).2
    simp [β, t₀, hD0, allenCahnIntervalFourier]
  · intro t
    let j : C(B, X × B) := ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩
    let Q : C(X × B, ℂ) →L[ℂ] AllenCahnIntervalL2 :=
      (ContinuousMap.toLp 2 haarAddCircle ℂ).comp (ContinuousMap.compCLM ℂ ℂ j)
    change Q U = D (t : ℝ)
    have hTerm (n : ℕ) : Q (mode n) = β n t • sineL2Mode n := by
      change ContinuousMap.toLp 2 haarAddCircle ℂ ((mode n).comp j) = _
      rw [show (mode n).comp j = β n t • sineCircleMode n from ContinuousMap.ext fun _ => rfl,
        map_smul]
      rfl
    have hQ : HasSum (fun n => β n t • sineL2Mode n) (Q U) := by
      simpa only [hTerm] using Q.hasSum hS.hasSum
    exact hQ.unique (interval_sinePair_hasSum (D (t : ℝ)) (fun k => (hCompat t k).1))

end Coelestis.Microstructure
