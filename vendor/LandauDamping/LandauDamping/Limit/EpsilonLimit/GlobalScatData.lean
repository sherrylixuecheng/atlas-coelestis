import LandauDamping.Limit.EpsilonLimit.GlobalScatReg
import LandauDamping.Limit.EpsilonLimit.GlobalDensityTail
import LandauDamping.Limit.EpsilonLimit.GlobalIncrement

/-!
# R11 Part B — the remaining pointwise fields, and the scale-uniform envelope bound

Three things stand between `Limit/EpsilonLimit/GlobalScatReg.lean` and the
`Limit.ScatteringData` bundle at the global carrier, and all three are about *negative* time or
about the **envelope**:

* `hstream` and `hpolysumm` are asked at **every real** `t`, where the bundle's own fields are
  proved at `t ≥ 0`.  Below the origin the carrier vanishes by construction
  (`Limit.GlobalEquationFamily.globalCoeff_of_neg`), so both are the zero family there.
* `Limit.GlobalEquationFamily.globalDuhamelIncrement` asks for local integrability of the
  mode-sum field envelope.  That is measurability (landed, `measurable_streamDensityNorm`) plus a
  **time-uniform** bound on `Limit.streamDensityNorm`, which the same `ℓ²_k` estimate that gives
  `hstream` already produces: its constant is `Csup` at the radius `λ†(t)`, and `Csup` is
  monotone in the radius (`FieldTrace.Csup_mono_mu`) while `λ†` is antitone, so the bound at
  `λ†(0)` serves every time at once.

## Interval and regime

Every real `t` for the two summability fields; `t ≥ 0` for the envelope bound; `d < 2q`,
`q ≤ ⌊m⌋`.

## Main results

* `Limit.GlobalEquationFamily.streamDensityNorm_le` — the time-uniform envelope bound.
* `Limit.GlobalEquationFamily.integrableOn_streamFieldEnvelope` — `globalDuhamelIncrement`'s
  `henv`.
* `Limit.GlobalEquationFamily.summable_weighted_scatCoeff_sq` — `Limit.ScatteringData.hstream`.
* `Limit.GlobalEquationFamily.polysumm_scatCoeff` — `Limit.ScatteringData.hpolysumm`.
* `Limit.xscatNorm_congr_ae` — the `L²`-insensitivity `duhamelIncrement` transfers through.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ComplexConjugate ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- **`Limit.xscatNorm` sees only the almost-everywhere class of its argument**, because
`Limit.sobolevNormQ` does. -/
theorem xscatNorm_congr_ae (Nscat : ℕ) {a b : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (h : ∀ alpha : Fin d → ℕ, a alpha =ᵐ[coeffMeasure d d] b alpha) :
    xscatNorm Nscat a = xscatNorm Nscat b := by
  rw [xscatNorm, xscatNorm]
  refine Finset.sum_congr rfl fun alpha _ => ?_
  rw [sobolevNormQ, sobolevNormQ, weightedCoeffSq_congr_ae _ (h alpha)]

namespace GlobalEquationFamily

variable {P : LDParameters d}

/-- **A time-uniform bound on the global carrier's streaming density norm.**

`Limit.GlobalEquationFamily.tsum_weighted_trace_sq_le` bounds every finite partial sum of the
radicand by `(C_sup(λ†(t))·M)²`; `FieldTrace.Csup_mono_mu` and the antitonicity of `λ†` replace
`λ†(t)` by `λ†(0)`, which makes the bound time-free.

Interval and regime: `t ≥ 0`; `d < 2q`, `q ≤ ⌊m⌋`. -/
theorem streamDensityNorm_le (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) {t : ℝ} (ht : 0 ≤ t) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : (H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.M = M)
    (hsm : ∀ eps : ℝ, 0 < eps → ∀ k : LatticeVec d, ContDiff ℝ ∞ fun ζ : X d =>
      ((H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.S eps).a t 0 k (xToEuclidean ζ))
    (hvel : ∀ eps : ℝ, 0 < eps →
      IsVelocityMomentFamily (((H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.S eps).a t))
    (hgev : ∀ eps : ℝ, 0 < eps → ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin
          (((H.horizon (Nat.ceil t + 1)).toEpsilonLimitSetup.S eps).a t α)) :
    streamDensityNorm P (H.globalCoeff t) t
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) * M := by
  classical
  set n : ℕ := Nat.ceil t + 1 with hn
  set D : EpsilonLimitSetup P := (H.horizon n).toEpsilonLimitSetup with hD
  have htn : t ∈ Set.Icc (0 : ℝ) D.T := H.mem_Icc_horizonCeil ht
  set C : ℝ := Csup d (Nat.floor P.m) (lam P t) P.s (P.sigma + 1) with hC
  set B : ℝ≥0∞ := (ENNReal.ofReal C * ENNReal.ofReal M) ^ 2 with hB
  have hBtop : B ≠ ⊤ := by
    rw [hB]
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hunif : ∀ F : Finset (LatticeVec d),
      ∀ᶠ eps in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∑ k ∈ F, ENNReal.ofReal ((sobolevGevreyWeight P.sigma (lam P t) P.s k
              (t • latticeToEuclidean k)
            * ‖(D.S eps).a t 0 k (t • latticeToEuclidean k)‖) ^ 2) ≤ B := by
    intro F
    filter_upwards [self_mem_nhdsWithin] with eps heps
    obtain ⟨lwin, Gwin, hlwin, hg⟩ := hgev eps heps
    have hraw := tsum_weighted_trace_sq_le_reg D htn heps (hsm eps heps) (hvel eps heps) hlwin hg F
    rwa [hM] at hraw
  have hfin := H.tsum_weighted_trace_sq_le hq hq0 ht n htn hunif
  have hsumm := H.summable_weighted_trace_sq hBtop hfin
  have hCnn : (0 : ℝ) ≤ C :=
    (Csup_pos d (Nat.floor P.m) (by omega) (lam P t) P.s (P.sigma + 1)).le
  have hBeq : B = ENNReal.ofReal ((C * M) ^ 2) := by
    rw [hB, ← ENNReal.ofReal_mul hCnn, ← ENNReal.ofReal_pow (mul_nonneg hCnn hM0)]
  -- the real `tsum` under the square root is at most `(C·M)²`
  have htsum : (∑' k : LatticeVec d,
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2) ≤ (C * M) ^ 2 := by
    have hofr : ENNReal.ofReal (∑' k : LatticeVec d,
        (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
          * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2)
        ≤ ENNReal.ofReal ((C * M) ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsumm, ← hBeq,
        ENNReal.tsum_eq_iSup_sum]
      exact iSup_le hfin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofr
  -- and the square root of the bound is `C·M`
  have hsqrt : streamDensityNorm P (H.globalCoeff t) t ≤ C * M := by
    rw [streamDensityNorm, Background.streamNormA]
    calc Real.sqrt (∑' k : LatticeVec d,
            (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
              * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2)
        ≤ Real.sqrt ((C * M) ^ 2) := Real.sqrt_le_sqrt htsum
      _ = C * M := Real.sqrt_sq (mul_nonneg hCnn hM0)
  refine hsqrt.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  rw [hC]
  exact Csup_mono_mu d (Nat.floor P.m) (lam_pos P t).le (lam_le_lam_zero P ht) P.s
    (by have := sigma_nonneg P; linarith)

/-- The three qualitative inputs of `Limit.GlobalEquationFamily.streamDensityNorm_le` and of
`Limit.GlobalEquationFamily.summable_weighted_globalTrace_sq`, read off a **given** scale family
through the horizon pin. -/
theorem scatFamilyInputs (H : GlobalEquationFamily P)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W}
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∀ eps : ℝ, 0 < eps → ∀ k : LatticeVec d, ContDiff ℝ ∞ fun zeta : X d =>
        ((H.horizon n).toEpsilonLimitSetup.S eps).a t 0 k (xToEuclidean zeta))
      ∧ (∀ eps : ℝ, 0 < eps →
          IsVelocityMomentFamily (((H.horizon n).toEpsilonLimitSetup.S eps).a t))
      ∧ (∀ eps : ℝ, 0 < eps → ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
          ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            GevBound lwin P.s Gwin
              (((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha)) := by
  classical
  have hfun : ∀ (eps : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha :=
    fun eps alpha => hHS n eps t alpha
  refine ⟨?_, ?_, ?_⟩
  · intro eps heps k
    rw [hfun eps 0]
    exact hSareg eps heps t k
  · intro eps heps
    have hall : ((H.horizon n).toEpsilonLimitSetup.S eps).a t = (S eps).a t := by
      funext alpha; exact hfun eps alpha
    rw [hall]
    exact hSvel eps heps t
  · intro eps heps
    obtain ⟨lwin, Gwin, hlwin, hg⟩ := hSgev eps heps t
    refine ⟨lwin, Gwin, hlwin, fun alpha halpha => ?_⟩
    rw [hfun eps alpha]
    exact (hg t ⟨ht, le_rfl⟩ alpha halpha).1

/-- **The time-uniform envelope bound, at a given scale family.** -/
theorem streamDensityNorm_le_of_family (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W} {M : ℝ} (hM0 : 0 ≤ M)
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    (hHM : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M = M)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    {t : ℝ} (ht : 0 ≤ t) :
    streamDensityNorm P (H.globalCoeff t) t
      ≤ Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) * M := by
  obtain ⟨hsm, hvel, hgev⟩ :=
    H.scatFamilyInputs hHS hSareg hSvel hSgev (Nat.ceil t + 1) ht
  exact H.streamDensityNorm_le hq hq0 ht hM0 (hHM (Nat.ceil t + 1)) hsm hvel hgev

/-- **`Limit.ScatteringData.hstream` at the scattering carrier, at every real time.**

Nonnegative times are `Limit.GlobalEquationFamily.summable_weighted_globalTrace_sq`; below the
origin the carrier vanishes and the family is identically zero. -/
theorem summable_weighted_scatCoeff_sq (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W} {M : ℝ}
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    (hHM : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M = M)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    (t : ℝ) :
    Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
        * ‖bareTrace (H.scatCoeff q t 0) t k‖) ^ 2 := by
  classical
  rw [H.scatCoeff_zero hq0 t]
  by_cases ht : 0 ≤ t
  · obtain ⟨hsm, hvel, hgev⟩ :=
      H.scatFamilyInputs hHS hSareg hSvel hSgev (Nat.ceil t + 1) ht
    exact H.summable_weighted_globalTrace_sq hq hq0 ht (hHM (Nat.ceil t + 1)) hsm hvel hgev
  · have hz : ∀ k : LatticeVec d,
        (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k)
          * ‖bareTrace (H.globalCoeff t) t k‖) ^ 2 = 0 := by
      intro k
      rw [bareTrace, H.globalCoeff_of_neg ht]
      simp
    simpa only [hz] using summable_zero

/-- **`Limit.ScatteringData.hpolysumm` at the scattering carrier, at every real time.** -/
theorem polysumm_scatCoeff (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) {W : LatticeVec d → ℂ} (hker : H.kernel = W)
    (t : ℝ) (j : Fin d) (mpow : ℕ) :
    Summable fun k : LatticeVec d =>
      ‖bareFieldCoeff W (H.scatCoeff q t 0) t k j‖ * latticeNorm k ^ mpow := by
  classical
  rw [H.scatCoeff_zero hq0 t]
  by_cases ht : 0 ≤ t
  · rw [← hker]
    exact H.globalFieldPolynomialSummable hq hq0 ht j mpow
  · have hz : ∀ k : LatticeVec d,
        ‖bareFieldCoeff W (H.globalCoeff t) t k j‖ * latticeNorm k ^ mpow = 0 := by
      intro k
      rw [bareFieldCoeff, bareTrace, H.globalCoeff_of_neg ht]
      simp
    simpa only [hz] using summable_zero

/-- **`Limit.GlobalEquationFamily.globalDuhamelIncrement`'s `henv`.**

The envelope is measurable in time (`measurable_streamDensityNorm`) and bounded on the window by
`(1+t')·C_scat·(C_sup·M)`, and `Set.Ioc t t'` has finite measure. -/
theorem integrableOn_streamFieldEnvelope (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) (hq1 : 1 + q ≤ Nat.floor P.m)
    {W : LatticeVec d → ℂ} {S : ∀ eps : ℝ, RegProfileSolution P eps W} {M : ℝ} (hM0 : 0 ≤ M)
    (hHS : ∀ (n : ℕ) (eps t : ℝ) (alpha : Fin d → ℕ),
      ((H.horizon n).toEpsilonLimitSetup.S eps).a t alpha = (S eps).a t alpha)
    (hHM : ∀ n : ℕ, (H.horizon n).toEpsilonLimitSetup.M = M)
    (hSareg : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ fun zeta : X d => (S eps).a t 0 k (xToEuclidean zeta))
    (hSvel : ∀ eps : ℝ, 0 < eps → ∀ t : ℝ, IsVelocityMomentFamily ((S eps).a t))
    (hSgev : ∀ eps : ℝ, 0 < eps → ∀ Twin : ℝ, ∃ lwin Gwin : ℝ, lam P 0 < lwin ∧
      ∀ t ∈ Set.Icc (0 : ℝ) Twin, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lwin P.s Gwin ((S eps).a t alpha) ∧
          GevBound lwin P.s Gwin (regProfileRhs eps W (S eps).f0 t ((S eps).a t) alpha))
    {C_W g t t' : ℝ} (hCW : 0 < C_W) (hg0 : 0 ≤ g) (ht : 0 ≤ t) :
    IntegrableOn (fun tau => streamFieldEnvelope P C_W (H.globalCoeff tau) g tau)
      (Set.Ioc t t') := by
  classical
  set Cbar : ℝ := Csup d (Nat.floor P.m) (lam P 0) P.s (P.sigma + 1) * M with hCbar
  have hCbar0 : 0 ≤ Cbar := by
    rw [hCbar]
    exact mul_nonneg (Csup_pos d (Nat.floor P.m) (by omega) (lam P 0) P.s (P.sigma + 1)).le hM0
  have hscat0 : (0 : ℝ) ≤ scatFieldConst d P C_W := scatFieldConst_nonneg P hCW
  have hmeas : Measurable fun tau : ℝ => streamFieldEnvelope P C_W (H.globalCoeff tau) g tau := by
    have h1 : Measurable fun tau : ℝ => (1 + tau) := by fun_prop
    have h2 : Measurable fun tau : ℝ => Real.exp (-(g * jbr tau ^ P.s)) := by
      refine Real.measurable_exp.comp (Measurable.neg ?_)
      exact (Volterra.Resolvent.continuous_jbr_rpow P.s).measurable.const_mul g
    have h3 := H.measurable_streamDensityNorm hq hq1
    exact h1.mul (((h2.mul h3).const_mul (scatFieldConst d P C_W)))
  refine Measure.integrableOn_of_bounded (M := (1 + |t'|) * (scatFieldConst d P C_W * Cbar))
    (measure_Ioc_lt_top).ne hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
  have htau0 : 0 ≤ tau := ht.trans htau.1.le
  have hle : streamDensityNorm P (H.globalCoeff tau) tau ≤ Cbar :=
    H.streamDensityNorm_le_of_family hq hq0 hM0 hHS hHM hSareg hSvel hSgev htau0
  have hexp : Real.exp (-(g * jbr tau ^ P.s)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : (0 : ℝ) ≤ g * jbr tau ^ P.s :=
      mul_nonneg hg0 (Real.rpow_nonneg (jbr_pos tau).le _)
    linarith
  have hexp0 : (0 : ℝ) < Real.exp (-(g * jbr tau ^ P.s)) := Real.exp_pos _
  have hsd0 : 0 ≤ streamDensityNorm P (H.globalCoeff tau) tau :=
    streamDensityNorm_nonneg P _ tau
  have htau' : tau ≤ |t'| := le_trans htau.2 (le_abs_self t')
  have hpos : (0 : ℝ) ≤ streamFieldEnvelope P C_W (H.globalCoeff tau) g tau :=
    streamFieldEnvelope_nonneg P hCW _ g htau0
  rw [Real.norm_eq_abs, abs_of_nonneg hpos, streamFieldEnvelope]
  have hinner : Real.exp (-(g * jbr tau ^ P.s)) * streamDensityNorm P (H.globalCoeff tau) tau
      ≤ Cbar := by
    calc Real.exp (-(g * jbr tau ^ P.s)) * streamDensityNorm P (H.globalCoeff tau) tau
        ≤ 1 * streamDensityNorm P (H.globalCoeff tau) tau :=
          mul_le_mul_of_nonneg_right hexp hsd0
      _ = streamDensityNorm P (H.globalCoeff tau) tau := one_mul _
      _ ≤ Cbar := hle
  have h1t : (0 : ℝ) ≤ 1 + tau := by linarith
  have hmid : scatFieldConst d P C_W *
      (Real.exp (-(g * jbr tau ^ P.s)) * streamDensityNorm P (H.globalCoeff tau) tau)
      ≤ scatFieldConst d P C_W * Cbar := mul_le_mul_of_nonneg_left hinner hscat0
  have h1t' : (1 : ℝ) + tau ≤ 1 + |t'| := by linarith
  exact mul_le_mul h1t' hmid (mul_nonneg hscat0 (mul_nonneg hexp0.le hsd0)) (by linarith)

end GlobalEquationFamily

end

end Limit

end LandauDamping
