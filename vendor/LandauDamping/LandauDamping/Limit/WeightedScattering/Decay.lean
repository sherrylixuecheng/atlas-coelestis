import LandauDamping.Limit.WeightedScattering.PuncturedField
import LandauDamping.Limit.WeightedScattering.Interp

/-!
# R6 Stage 7 — the unweighted scattering difference decays stretched-exponentially

`PuncturedField.lean` produced the pointwise field bound with the factor `e^{−g⟨τ⟩^s}` for every
`0 ≤ g ≤ λ_∞`. This module runs that factor through the rest of `prop:P15-scattering`'s chain —
the Cauchy–Schwarz step, the Duhamel increment, and the `t' → ∞` limit — and lands

    ‖f(t) − f_∞‖_{X_scat} ≤ C·ε₀·e^{−g⟨t⟩^s} ,   0 ≤ g ≤ λ_∞ ,

which is exactly the hypothesis `hdecay` of `Limit.xscatGevNorm_le_rate_of_decay`.

## Why no `ε` is lost in `g`

The tail integral is *not* estimated by pulling a polynomial out of a stretched exponential. It is
estimated by the trivial monotonicity `e^{−g⟨τ⟩^s} ≤ e^{−g⟨t⟩^s}` for `τ ≥ t ≥ 0`, applied
**before** the Cauchy–Schwarz step, so the constant factor comes straight out of the lower
integral and the remaining integral is the landed `scatWeightTail`. The rate is therefore `g` on
the nose, for every `g ≤ λ_∞` including `g = λ_∞` itself — no `g < λ_∞` epsilon appears anywhere.

## The `t' → ∞` limit

`Limit.scattering` proves its quantitative clause inside its own `Lp` construction, so the decay
bound cannot be read off it. `xscatNorm_le_of_increment_bound` recovers the limit from outside,
using only the two `Lp` clauses `scattering` already exports: the triangle inequality
`xscatNorm_add_le` against a far-away time `t'`, plus the fact that the `L²` distance to `f_∞`
tends to `0`. Nothing about how `f_∞` was built is used.

## Interval and regime

Every `t ≥ 0`, at any `ScatteringData` bundle; `0 ≤ g ≤ λ_∞`. `λ_∞` is the ceiling — see
`PuncturedField.lean`'s docstring.

## Source

`cleanLD.tex` `prop:P15-scattering` and `thm:MV` (`:142-153`), scattering clause. Register entry
`_formalization/deferrals.yaml#MATH-R6-unweighted-decay`.

## Main definitions and theorems

* `Limit.scatDecayConst` — the constant of the decay bound, before `ε₀`.
* `Limit.field_L1_tail_le_decay` — the `L¹_τ` field bound with the decay factor.
* `Limit.scatIncrement_le_decay` — the `X_scat` increment with the decay factor.
* `Limit.xscatNorm_le_of_increment_bound` — the `t' → ∞` limit, from outside `scattering`.
* `Limit.xscatNorm_le_decay` — `hdecay`, discharged at every `0 ≤ g ≤ λ_∞`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex
open PeriodicBox PeriodicSynthesis

open scoped ENNReal

variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
variable {C_W gamma : ℝ} {Nscat mrange qtr : ℕ} {KRho KEner eps0 CDuh : ℝ}

/-! ## The `L¹_τ` field bound, with the decay factor -/

/-- `⟨t⟩ ≤ ⟨τ⟩` on the forward half-line. -/
theorem jbr_le_jbr_of_le_nonneg {t τ : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) : jbr t ≤ jbr τ := by
  rw [jbr_real, jbr_real]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- **`prop:P15-scattering`'s `L¹_τ` field bound, with the stretched-exponential factor.**

    ∫_t^{t'} ‖𝓕[f](τ)‖_{W^{1,∞}} dτ
      ≤ e^{−g⟨t⟩^s}·C·(∫_t^∞(1+τ)²⟨τ⟩^{-2b})^{1/2}·(∫_t^∞⟨τ⟩^{2b}‖Aρ̂(τ)‖²)^{1/2}

Identical to `Limit.field_L1_tail_le` except that `field_le_streamNorm_decay` replaces
`field_le_streamNorm` in the pointwise step, and the resulting `e^{−g⟨τ⟩^s}` is frozen at its
largest value `e^{−g⟨t⟩^s}` *before* Cauchy–Schwarz. Regime: `t ≥ 0`, `0 ≤ g ≤ λ_∞`. -/
theorem field_L1_tail_le_decay (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' g : ℝ} (ht : 0 ≤ t) (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf) :
    (∫⁻ τ in Set.Ioc t t', phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ))
      ≤ ENNReal.ofReal (Real.exp (-(g * jbr t ^ P.s)))
          * (ENNReal.ofReal (scatFieldConst d P C_W)
            * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
                * ∫⁻ τ in Set.Ioi t,
                    ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2))
              ^ ((1 : ℝ) / 2))) := by
  classical
  have hCnn : (0 : ℝ) ≤ scatFieldConst d P C_W := scatFieldConst_nonneg P SD.hCW
  set C : ℝ := scatFieldConst d P C_W with hCdef
  set Et : ℝ := Real.exp (-(g * jbr t ^ P.s)) with hEtdef
  have hEt0 : (0 : ℝ) < Et := Real.exp_pos _
  set G : ℝ → ℝ := fun τ => streamDensityNorm P (SD.f τ 0) τ with hGdef
  set gg : ℝ → ℝ≥0∞ := fun τ => ENNReal.ofReal (jbr τ ^ P.b * G τ) with hggdef
  have hGm : Measurable G := SD.hstreamMeas
  have hwm : AEMeasurable (scatWeight P) (volume.restrict (Set.Ioi t)) := by
    refine Measurable.aemeasurable ?_
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.add measurable_id).mul (continuous_jbr_rpow _).measurable
  have hgm : AEMeasurable gg (volume.restrict (Set.Ioi t)) := by
    refine Measurable.aemeasurable ?_
    exact ENNReal.measurable_ofReal.comp ((continuous_jbr_rpow _).measurable.mul hGm)
  set c : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal Et with hcdef
  have hctop : c ≠ ⊤ := by
    rw [hcdef]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  -- Step 1: enlarge the interval to the tail
  have hstep1 : (∫⁻ τ in Set.Ioc t t', phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ))
      ≤ ∫⁻ τ in Set.Ioi t, phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ) :=
    lintegral_mono_set fun τ hτ => hτ.1
  -- Step 2: the decayed pointwise bound, with the exponential frozen at `t`
  have hptw : ∀ τ ∈ Set.Ioi t,
      phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ)
        ≤ c * (scatWeight P τ * gg τ) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := le_trans ht (le_of_lt hτ)
    have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
    have hG0 : (0 : ℝ) ≤ G τ := streamDensityNorm_nonneg P _ _
    -- the exponential is largest at the left endpoint
    have hjmono : jbr t ≤ jbr τ := jbr_le_jbr_of_le_nonneg ht (le_of_lt hτ)
    have hrpow : jbr t ^ P.s ≤ jbr τ ^ P.s :=
      Real.rpow_le_rpow (jbr_pos t).le hjmono (s_pos P).le
    have hEmono : Real.exp (-(g * jbr τ ^ P.s)) ≤ Et := by
      rw [hEtdef]
      refine Real.exp_le_exp.mpr ?_
      have : g * jbr t ^ P.s ≤ g * jbr τ ^ P.s := mul_le_mul_of_nonneg_left hrpow hg0
      linarith
    have hw0 : (0 : ℝ) ≤ (1 + τ) * jbr τ ^ (-P.b) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hjb.le _)
    have hg0' : (0 : ℝ) ≤ jbr τ ^ P.b * G τ :=
      mul_nonneg (Real.rpow_nonneg hjb.le _) hG0
    have hcancel : (1 + τ) * G τ
        = ((1 + τ) * jbr τ ^ (-P.b)) * (jbr τ ^ P.b * G τ) := by
      rw [mul_assoc, ← mul_assoc (jbr τ ^ (-P.b)), ← Real.rpow_add hjb]
      norm_num
    have hfac : c * (scatWeight P τ * gg τ)
        = ENNReal.ofReal ((1 + τ) * (C * (Et * G τ))) := by
      rw [hcdef, scatWeight, hggdef, ← ENNReal.ofReal_mul hw0,
        mul_assoc, ← ENNReal.ofReal_mul hEt0.le, ← ENNReal.ofReal_mul hCnn]
      congr 1
      rw [← hcancel]
      ring
    rw [hfac]
    refine le_trans (field_le_streamNorm_decay SD hτ0 hg0 hg) (ENNReal.ofReal_le_ofReal ?_)
    have h1τ : (0 : ℝ) ≤ 1 + τ := by linarith
    have hmul : Real.exp (-(g * jbr τ ^ P.s)) * G τ ≤ Et * G τ :=
      mul_le_mul_of_nonneg_right hEmono hG0
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul hCnn) h1τ
  have hstep2 : (∫⁻ τ in Set.Ioi t, phaseSupSobolevNorm 1 (barePullbackField W (SD.f τ 0) τ))
      ≤ c * ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ := by
    have hmono := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioi hptw
    rwa [lintegral_const_mul' _ _ hctop] at hmono
  -- Step 3: Cauchy–Schwarz in `ℝ≥0∞`
  have hCS : (∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ) ^ 2
      ≤ (∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2) * ∫⁻ τ in Set.Ioi t, gg τ ^ 2 :=
    CylinderFourier.lintegral_mul_sq_le _ hwm hgm
  have hgsq : (∫⁻ τ in Set.Ioi t, gg τ ^ 2)
      = ∫⁻ τ in Set.Ioi t,
          ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2) := by
    refine lintegral_congr fun τ => ?_
    have hjb : (0 : ℝ) < jbr τ := jbr_pos τ
    have hG0 : (0 : ℝ) ≤ G τ := streamDensityNorm_nonneg P _ _
    have hg0' : (0 : ℝ) ≤ jbr τ ^ P.b * G τ := mul_nonneg (Real.rpow_nonneg hjb.le _) hG0
    have hsq2 : (jbr τ ^ P.b) ^ 2 = jbr τ ^ (2 * P.b) := by
      rw [← Real.rpow_natCast (jbr τ ^ P.b) 2, ← Real.rpow_mul hjb.le]
      congr 1
      push_cast
      ring
    rw [hggdef, ← ENNReal.ofReal_pow hg0', mul_pow, hsq2]
  have hroot : (∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ)
      ≤ ((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
          * ∫⁻ τ in Set.Ioi t, gg τ ^ 2) ^ ((1 : ℝ) / 2) := by
    have h2 := ENNReal.rpow_le_rpow hCS (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
    have hxx : ((∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ) ^ 2) ^ ((1 : ℝ) / 2)
        = ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ := by
      rw [← ENNReal.rpow_natCast (∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ) 2,
        ← ENNReal.rpow_mul]
      norm_num
    rwa [hxx] at h2
  have hfinal : c * ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ
      ≤ ENNReal.ofReal Et * (ENNReal.ofReal C
          * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
              * ∫⁻ τ in Set.Ioi t,
                  ENNReal.ofReal (jbr τ ^ (2 * P.b) * streamDensityNorm P (SD.f τ 0) τ ^ 2))
            ^ ((1 : ℝ) / 2))) := by
    rw [← hgsq, hcdef]
    calc ENNReal.ofReal C * ENNReal.ofReal Et * ∫⁻ τ in Set.Ioi t, scatWeight P τ * gg τ
        ≤ ENNReal.ofReal C * ENNReal.ofReal Et
            * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
                * ∫⁻ τ in Set.Ioi t, gg τ ^ 2) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = ENNReal.ofReal Et * (ENNReal.ofReal C
            * (((∫⁻ τ in Set.Ioi t, scatWeight P τ ^ 2)
                * ∫⁻ τ in Set.Ioi t, gg τ ^ 2) ^ ((1 : ℝ) / 2))) := by ring
  exact le_trans hstep1 (le_trans hstep2 hfinal)

/-! ## The increment, and the constant -/

/-- **The `X_scat` increment estimate with the decay factor.**

`scatIncrement_le`, at a general decay rate `g` rather than at `g = 0`. Regime:
`0 ≤ t ≤ t'`, `0 ≤ g ≤ λ_∞`.

⚠ Since the 2026-09-06 re-contraction of `ScatteringData.duhamelIncrement` this runs on the
**mode-sum envelope** `streamFieldEnvelope … g` rather than on `phaseSupSobolevNorm`, so the step
that used to be `field_L1_tail_le_decay` is now `envelope_L1_tail_le` with the exponential frozen
at `E = e^{−g⟨t⟩^s}` (legitimate by `jbr_le_jbr_of_le_nonneg`). The `g` in the bundle field is
exactly what keeps this theorem's conclusion — and hence the whole R6 decay chain — unchanged:
at the mode-sum envelope the stretched-exponential factor is bought by the Gevrey radius drop
(`streamNormA_punctured_radius_drop_le`), not by anything about the sup norm. -/
theorem scatIncrement_le_decay (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' g : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf) :
    xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      ≤ CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P t).toReal)
          * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t)
          * Real.exp (-(g * jbr t ^ P.s)) := by
  set C : ℝ := scatFieldConst d P C_W with hCdef
  have hC0 : 0 ≤ C := scatFieldConst_nonneg P SD.hCW
  set Et : ℝ := Real.exp (-(g * jbr t ^ P.s)) with hEtdef
  have hEt0 : (0 : ℝ) < Et := Real.exp_pos _
  set X : ℝ≥0∞ := scatWeightTail P t with hXdef
  set Y : ℝ≥0∞ := scatTailE P (fun τ => SD.f τ 0) t with hYdef
  have hXtop : X ≠ ⊤ := scatWeightTail_ne_top P ht
  have hYtop : Y ≠ ⊤ := scatTailE_ne_top SD ht
  have hprodtop : (X * Y) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hXtop hYtop)
  -- the exponential is largest at the left endpoint of the window
  have hE : ∀ τ : ℝ, t ≤ τ → Real.exp (-(g * jbr τ ^ P.s)) ≤ Et := by
    intro τ hτ
    rw [hEtdef]
    refine Real.exp_le_exp.mpr ?_
    have hjmono : jbr t ≤ jbr τ := jbr_le_jbr_of_le_nonneg ht hτ
    have hrpow : jbr t ^ P.s ≤ jbr τ ^ P.s :=
      Real.rpow_le_rpow (jbr_pos t).le hjmono (s_pos P).le
    have : g * jbr t ^ P.s ≤ g * jbr τ ^ P.s := mul_le_mul_of_nonneg_left hrpow hg0
    linarith
  have hL1 : (∫⁻ τ in Set.Ioc t t',
        ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ))
      ≤ ENNReal.ofReal Et * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2))) :=
    envelope_L1_tail_le SD ht hEt0.le hE
  have hRtop : ENNReal.ofReal Et * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hprodtop)
  have hLfin : (∫⁻ τ in Set.Ioc t t',
      ENNReal.ofReal (streamFieldEnvelope P C_W (SD.f τ 0) g τ)) ≠ ⊤ :=
    ne_top_of_le_ne_top hRtop hL1
  have hBoch : (∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) g τ)
      ≤ (ENNReal.ofReal Et * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2)))).toReal :=
    le_trans (integral_envelope_le SD ht hLfin) (ENNReal.toReal_mono hRtop hL1)
  have hXr : (0 : ℝ) ≤ X.toReal := ENNReal.toReal_nonneg
  have hYr : (0 : ℝ) ≤ Y.toReal := ENNReal.toReal_nonneg
  have hRHS : (ENNReal.ofReal Et * (ENNReal.ofReal C * ((X * Y) ^ ((1 : ℝ) / 2)))).toReal
      = Et * (C * (Real.sqrt X.toReal * Real.sqrt Y.toReal)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hEt0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC0, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul hXr]
  have hduh := SD.duhamel_identity hg0 hg ht htt
  rw [hRHS] at hBoch
  calc xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      ≤ CDuh * ∫ τ in Set.Ioc t t', streamFieldEnvelope P C_W (SD.f τ 0) g τ := hduh
    _ ≤ CDuh * (Et * (C * (Real.sqrt X.toReal * Real.sqrt Y.toReal))) :=
        mul_le_mul_of_nonneg_left hBoch SD.hCDuh
    _ = CDuh * C * Real.sqrt X.toReal * Real.sqrt Y.toReal * Et := by ring

/-- **The constant of the decay bound**, before the factor `ε₀`:
`C_Duh·C(d,σ,C_W)·(∫_0^∞(1+τ)²⟨τ⟩^{-2b})^{1/2}·2K_ρ`. Depends on the fixed data only — not on
`t`, not on `g`, and not on `ε₀`. -/
noncomputable def scatDecayConst (P : LDParameters d) (C_W KRho CDuh : ℝ) : ℝ :=
  CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P 0).toReal) * (2 * KRho)

theorem scatDecayConst_nonneg (P : LDParameters d) {C_W KRho CDuh : ℝ} (hCW : 0 < C_W)
    (hKRho : 0 ≤ KRho) (hCDuh : 0 ≤ CDuh) : 0 ≤ scatDecayConst P C_W KRho CDuh := by
  have h1 : (0 : ℝ) ≤ scatFieldConst d P C_W := scatFieldConst_nonneg P hCW
  rw [scatDecayConst]
  positivity

/-- **The increment, in the shape `hdecay` wants**: a fixed constant times `ε₀` times
`e^{−g⟨t⟩^s}`. The two tail factors of `scatIncrement_le_decay` are spent here — the
Cauchy–Schwarz weight monotonically by `scatWeightTail_mono`, the density by
`ScatteringData.rhoTail`. -/
theorem scatIncrement_le_expDecay (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {t t' g : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf) :
    xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      ≤ scatDecayConst P C_W KRho CDuh * eps0 * Real.exp (-(g * jbr t ^ P.s)) := by
  have hC0 : (0 : ℝ) ≤ scatFieldConst d P C_W := scatFieldConst_nonneg P SD.hCW
  have hKR0 : (0 : ℝ) ≤ 2 * KRho * eps0 := by
    have h1 := SD.hKRho; have h2 := SD.heps0; positivity
  have hEt0 : (0 : ℝ) < Real.exp (-(g * jbr t ^ P.s)) := Real.exp_pos _
  have hmain := scatIncrement_le_decay SD ht htt hg0 hg
  -- the Cauchy–Schwarz weight tail is largest at the origin
  have hmono : Real.sqrt ((scatWeightTail P t).toReal)
      ≤ Real.sqrt ((scatWeightTail P 0).toReal) := by
    refine Real.sqrt_le_sqrt (ENNReal.toReal_mono (scatWeightTail_ne_top P (le_refl (0 : ℝ))) ?_)
    exact scatWeightTail_mono P ht
  -- the density tail is bounded
  have hY : Real.sqrt (scatTail P (fun τ => SD.f τ 0) t) ≤ 2 * KRho * eps0 := by
    refine le_trans (Real.sqrt_le_sqrt (scatTail_le SD ht)) ?_
    rw [Real.sqrt_sq hKR0]
  have hCD0 : (0 : ℝ) ≤ CDuh * scatFieldConst d P C_W := mul_nonneg SD.hCDuh hC0
  have hstep : CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P t).toReal)
        * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t)
      ≤ scatDecayConst P C_W KRho CDuh * eps0 := by
    rw [scatDecayConst]
    calc CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P t).toReal)
          * Real.sqrt (scatTail P (fun τ => SD.f τ 0) t)
        ≤ CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P 0).toReal)
            * (2 * KRho * eps0) := by
          gcongr
      _ = CDuh * scatFieldConst d P C_W * Real.sqrt ((scatWeightTail P 0).toReal) * (2 * KRho)
            * eps0 := by ring
  refine le_trans hmain ?_
  exact mul_le_mul_of_nonneg_right hstep hEt0.le

/-! ## The `t' → ∞` limit, from outside `Limit.scattering` -/

/-- **A uniform increment bound passes to the scattering profile.**

If every forward increment from `t` is `≤ B`, and the `L²` distance from `f(t')` to `f_∞` tends to
`0`, then `‖f(t) − f_∞‖_{X_scat} ≤ B`. Triangle inequality (`xscatNorm_add_le`) at a far-away `t'`,
then `t' → ∞`. No sign condition on `t` is needed — `hincr` already looks only forward.

This is what lets a *new* increment bound be pushed to the limit without re-entering
`Limit.scattering`'s `Lp` construction: the only facts used about `f_∞` are the two `Lp` clauses
that theorem already exports. -/
theorem xscatNorm_le_of_increment_bound
    (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {finf : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (hmemInf : ∀ α, MemLp (finf α) 2 (coeffMeasure d d))
    (hconvE : ∀ α ∈ multiIndexLeDeg d Nscat,
      Filter.Tendsto
        (fun t => eLpNorm (mixedCoeffUncurry (SD.f t α) - finf α) 2 (coeffMeasure d d))
        Filter.atTop (nhds 0))
    {B t : ℝ}
    (hincr : ∀ t' : ℝ, t ≤ t' →
      xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
        ≤ B) :
    xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α) ≤ B := by
  classical
  -- the `X_scat` distance to the profile, read in `ℝ≥0∞`
  set D : ℝ → ℝ := fun t' =>
    ∑ α ∈ multiIndexLeDeg d Nscat,
      (eLpNorm (mixedCoeffUncurry (SD.f t' α) - finf α) 2 (coeffMeasure d d)).toReal with hDdef
  have hmemsub : ∀ (t' : ℝ) (α : Fin d → ℕ),
      MemLp (mixedCoeffUncurry (SD.f t' α) - finf α) 2 (coeffMeasure d d) :=
    fun t' α => (memLp_two_of_scatteringData SD t' α).sub (hmemInf α)
  have hDeq : ∀ t' : ℝ,
      xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t' α) - finf α) = D t' := by
    intro t'
    refine Finset.sum_congr rfl fun α _ => ?_
    exact sobolevNormQ_zero_eq_eLpNorm (hmemsub t' α).aestronglyMeasurable
  -- the triangle inequality at a far-away time
  have htri : ∀ t' : ℝ, t ≤ t' →
      xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α) ≤ B + D t' := by
    intro t' htt
    have ha : ∀ α : Fin d → ℕ,
        AEStronglyMeasurable
          (mixedCoeffUncurry (SD.f t α) - mixedCoeffUncurry (SD.f t' α)) (coeffMeasure d d) :=
      fun α => (SD.hmeas t α).sub (SD.hmeas t' α)
    have hb : ∀ α : Fin d → ℕ,
        AEStronglyMeasurable (mixedCoeffUncurry (SD.f t' α) - finf α) (coeffMeasure d d) :=
      fun α => (SD.hmeas t' α).sub (hmemInf α).aestronglyMeasurable
    have hat : ∀ α : Fin d → ℕ,
        weightedCoeffSq (sobolevWeight (0 : ℝ))
          (mixedCoeffUncurry (SD.f t α) - mixedCoeffUncurry (SD.f t' α)) ≠ ⊤ := fun α =>
      weightedCoeffSq_sub_ne_top_bare (measurable_sobolevWeight (0 : ℝ))
        (SD.hmeas t α) (SD.hmeas t' α) (SD.hfin t α) (SD.hfin t' α)
    have hbt : ∀ α : Fin d → ℕ,
        weightedCoeffSq (sobolevWeight (0 : ℝ))
          (mixedCoeffUncurry (SD.f t' α) - finf α) ≠ ⊤ := fun α =>
      weightedCoeffSq_sub_ne_top_bare (measurable_sobolevWeight (0 : ℝ))
        (SD.hmeas t' α) (hmemInf α).aestronglyMeasurable (SD.hfin t' α)
        (weightedCoeffSq_zero_ne_top_of_memLp (hmemInf α))
    have hadd := xscatNorm_add_le Nscat
      (a := fun α => mixedCoeffUncurry (SD.f t α) - mixedCoeffUncurry (SD.f t' α))
      (b := fun α => mixedCoeffUncurry (SD.f t' α) - finf α) ha hb hat hbt
    have hsplit : (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        = (fun α => mixedCoeffUncurry (SD.f t α) - mixedCoeffUncurry (SD.f t' α))
          + (fun α => mixedCoeffUncurry (SD.f t' α) - finf α) := by
      funext α
      funext p
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    -- the first half is the increment, up to a sign
    have hflip : xscatNorm Nscat
          (fun α => mixedCoeffUncurry (SD.f t α) - mixedCoeffUncurry (SD.f t' α))
        = xscatNorm Nscat
          (fun α => mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α)) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      have hneg : (mixedCoeffUncurry (SD.f t α) - mixedCoeffUncurry (SD.f t' α))
          = -(mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α)) := by
        funext p
        simp only [Pi.neg_apply, Pi.sub_apply]
        ring
      change sobolevNormQ 0 (mixedCoeffUncurry (SD.f t α) - mixedCoeffUncurry (SD.f t' α))
        = sobolevNormQ 0 (mixedCoeffUncurry (SD.f t' α) - mixedCoeffUncurry (SD.f t α))
      rw [hneg, sobolevNormQ_neg]
    rw [hsplit]
    refine le_trans hadd ?_
    rw [hflip, hDeq t']
    linarith [hincr t' htt]
  -- the distance to the profile vanishes
  have hne : ∀ (t' : ℝ) (α : Fin d → ℕ),
      eLpNorm (mixedCoeffUncurry (SD.f t' α) - finf α) 2 (coeffMeasure d d) ≠ ⊤ :=
    fun t' α => (hmemsub t' α).eLpNorm_ne_top
  have hDtend : Filter.Tendsto D Filter.atTop (nhds 0) := by
    have hsum := tendsto_finsetSum (multiIndexLeDeg d Nscat)
      (f := fun α t' =>
        (eLpNorm (mixedCoeffUncurry (SD.f t' α) - finf α) 2 (coeffMeasure d d)).toReal)
      (a := fun _ => (0 : ℝ))
      (fun α hα => by
        have h := (ENNReal.tendsto_toReal_iff (fun t' => hne t' α) ENNReal.zero_ne_top).mpr
          (by simpa using hconvE α hα)
        simpa using h)
    simpa [hDdef] using hsum
  have hlim : Filter.Tendsto (fun t' : ℝ => B + D t') Filter.atTop (nhds B) := by
    have := hDtend.const_add B
    simpa using this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Filter.eventually_ge_atTop t] with t' htt
  exact htri t' htt

/-! ## `hdecay`, discharged -/

/-- **The unweighted scattering difference decays stretched-exponentially.**

    ‖f(t) − f_∞‖_{X_scat} ≤ C_dec·ε₀·e^{−g⟨t⟩^s}   for every `0 ≤ g ≤ λ_∞`,

with `C_dec = scatDecayConst P C_W K_ρ C_Duh` depending on the fixed data only. This is exactly
the hypothesis `hdecay` of `Limit.xscatGevNorm_le_rate_of_decay` and of
`Limit.weighted_scattering`'s last clause, and it closes register entry
`MATH-R6-unweighted-decay`'s analytic content.

`f_∞` is the profile of `Limit.scattering`; the hypotheses `hmemInf`/`hconvE` are the two `Lp`
clauses that theorem exports. Regime: `t ≥ 0`, `0 ≤ g ≤ λ_∞`. -/
theorem xscatNorm_le_decay (SD : ScatteringData P W C_W gamma Nscat mrange qtr KRho KEner eps0 CDuh)
    {finf : (Fin d → ℕ) → CoeffIndex d d → ℂ}
    (hmemInf : ∀ α, MemLp (finf α) 2 (coeffMeasure d d))
    (hconvE : ∀ α ∈ multiIndexLeDeg d Nscat,
      Filter.Tendsto
        (fun t => eLpNorm (mixedCoeffUncurry (SD.f t α) - finf α) 2 (coeffMeasure d d))
        Filter.atTop (nhds 0))
    {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf) :
    ∀ t : ℝ, 0 ≤ t →
      xscatNorm Nscat (fun α => mixedCoeffUncurry (SD.f t α) - finf α)
        ≤ scatDecayConst P C_W KRho CDuh * eps0 * Real.exp (-(g * jbr t ^ P.s)) := by
  intro t ht
  refine xscatNorm_le_of_increment_bound SD hmemInf hconvE fun t' htt => ?_
  exact scatIncrement_le_expDecay SD ht htt hg0 hg

end Limit

end LandauDamping
