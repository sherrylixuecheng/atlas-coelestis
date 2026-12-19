import LandauDamping.Limit.EpsilonLimit.JointRegularity.RhsClass
import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Directional

/-!
# R8 Stage 4 — the two multiplicands of the profile equation are Gevrey

The `α = 0` profile equation contracts the field against exactly two coefficient fields,

    unregProfileRhs W f⁰ t (fun _ => b) 0
      = −shearDot t Ê[b] (gradVCoeff f⁰ 0) − shearDot t Ê[b] (dtMul t b) ,

and `PhysicalPDE/ShearInversion.lean` needs each of them in a `HasMixedGevreyDecay` class in order
to invert the convolution.  Neither membership is landed: `JointRegularity/RhsDecay.lean` bounds
the *assembled* shear sums, never the multiplicands on their own, because the `ε`-limit packet
never had to invert anything.  This module supplies the two memberships, and nothing else.

## Where the polynomial loss goes

Both multiplicands are the coefficient field times a *symbol of order one* — `i(η − tk)_j` for the
streaming multiplier and `iη_j` for the equilibrium gradient — so both cost one power of the
bracket, which is paid for by halving the Gevrey rate:

    ⟨k,η⟩ · e^{−λ⟨k,η⟩^s} ≤ gevreyTailConst(λ/2, s, 1) · e^{−(λ/2)⟨k,η⟩^s} ,

`RhsDecay.lean`'s `rpow_mul_exp_neg_two_mul_rpow_le` at `q = 1`.  The streaming multiplier pays an
extra `(1 + T)` for the shear `‖η − tk‖ ≤ (1+T)⟨k,η⟩` on the horizon, which is
`norm_shift_le_mul_mixedBracket`; the equilibrium gradient pays an extra `e^{λ₀}` for converting its
*linear* exponential decay `e^{−λ₀‖η‖}` into the bracket form `e^{−λ₀⟨η⟩^s}`, which is
`exp_neg_mul_norm_le_exp_neg_mul_jbr_rpow` and is the one place `s ≤ 1` is genuinely needed.

## The equilibrium is a single mode

`gradVCoeff f⁰ 0 j` vanishes at every `k ≠ 0` because `f⁰` is spatially homogeneous
(`EpsilonLimitSetup.f0_eq_zero_of_ne`, from `RegProfileSolution.hf0hom`), so the bound at `k ≠ 0`
is `0 ≤ RHS` and only the zero mode carries content — where `mixedBracket 0 η = ⟨η⟩`
(`mixedBracket_zero_left`).  That is why a hypothesis about the single fibre `f⁰₀(0, ·)` suffices
for a bound uniform in `k`.

## Interval and regime

The horizon `[0, T]` for the streaming multiplier (through the shear bound only — no other estimate
sees `t`), every `t` for the equilibrium gradient.  Gevrey order `s ∈ (0, 1]`; the strict inequality
`P.s < 1` of `LDParameters` is not needed, only `s ≤ 1`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis

noncomputable section

variable {d : ℕ}

/-! ## The streaming multiplier -/

/-- The Gevrey amplitude of `dtMul t a j`: one power of the bracket, at half the rate, times the
horizon factor of the shear. -/
def dtMulConst (C lam s T : ℝ) : ℝ := (1 + T) * C * gevreyTailConst (lam / 2) s 1

theorem dtMulConst_nonneg {C lam s T : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hs : 0 < s)
    (hT : 0 ≤ T) : 0 ≤ dtMulConst C lam s T := by
  have hpos : 0 < gevreyTailConst (lam / 2) s 1 :=
    gevreyTailConst_pos (by linarith) hs zero_le_one
  have h1 : (0 : ℝ) ≤ 1 + T := by linarith
  exact mul_nonneg (mul_nonneg h1 hC) hpos.le

/-- **The streaming multiplier is Gevrey**, at half the rate.

`dtMul t a j (k, η) = i(η − tk)_j · a(k,η)`, so the bound is the shear estimate
`‖η − tk‖ ≤ (1+T)⟨k,η⟩` followed by the one-power absorption
`⟨k,η⟩e^{−λ⟨k,η⟩^s} ≤ gevreyTailConst(λ/2,s,1)e^{−(λ/2)⟨k,η⟩^s}`.

Interval: `t ∈ [0, T]`, which is where `norm_shift_le_mul_mixedBracket` holds. -/
theorem HasMixedGevreyDecay.dtMul {a : MixedCoeffField d d} {C lam s : ℝ}
    (h : HasMixedGevreyDecay a C lam s) {T t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d) :
    HasMixedGevreyDecay (Limit.dtMul t a j) (dtMulConst C lam s T) (lam / 2) s where
  lam_pos := by linarith [h.lam_pos]
  s_pos := h.s_pos
  fiber_cont := by
    intro k
    have hsym : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
        Nonlinear.dtSymbol t k eta j) := by
      have hcoord : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
          ((eta - t • latticeToEuclidean k) j : ℝ)) :=
        (PiLp.continuous_apply 2 (fun _ => ℝ) j).comp
          (continuous_id.sub continuous_const)
      exact continuous_const.mul (Complex.continuous_ofReal.comp hcoord)
    exact hsym.mul (h.fiber_cont k)
  norm_le := by
    intro k eta
    have hC := h.const_nonneg
    have hbr : (0 : ℝ) ≤ mixedBracket k eta := le_trans zero_le_one (one_le_mixedBracket k eta)
    have hshift : ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖
        ≤ (1 + T) * mixedBracket k eta := norm_shift_le_mul_mixedBracket ht k eta
    have hcoord : |((eta - t • latticeToEuclidean k) j : ℝ)|
        ≤ ‖eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (eta - t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) j
    have hnorm : ‖Limit.dtMul t a j k eta‖
        = |((eta - t • latticeToEuclidean k) j : ℝ)| * ‖a k eta‖ := by
      rw [dtMul_apply, Nonlinear.dtSymbol_apply, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have habs : ‖Limit.dtMul t a j k eta‖
        ≤ ((1 + T) * mixedBracket k eta) * (C * Real.exp (-(lam * mixedBracket k eta ^ s))) := by
      rw [hnorm]
      exact mul_le_mul (hcoord.trans hshift) (h.norm_le k eta) (norm_nonneg _)
        (mul_nonneg (by linarith [ht.1, ht.2]) hbr)
    refine habs.trans ?_
    have habsorb : mixedBracket k eta ^ (1 : ℝ) *
          Real.exp (-(2 * (lam / 2) * mixedBracket k eta ^ s))
        ≤ gevreyTailConst (lam / 2) s 1 * Real.exp (-(lam / 2 * mixedBracket k eta ^ s)) :=
      rpow_mul_exp_neg_two_mul_rpow_le (by linarith [h.lam_pos]) h.s_pos zero_le_one hbr
    rw [Real.rpow_one] at habsorb
    have hrw : (2 : ℝ) * (lam / 2) = lam := by ring
    rw [hrw] at habsorb
    have hfac : ((1 + T) * mixedBracket k eta) * (C * Real.exp (-(lam * mixedBracket k eta ^ s)))
        = ((1 + T) * C) *
            (mixedBracket k eta * Real.exp (-(lam * mixedBracket k eta ^ s))) := by ring
    rw [hfac, dtMulConst]
    have hcoef : (0 : ℝ) ≤ (1 + T) * C := mul_nonneg (by linarith [ht.1, ht.2]) hC
    calc ((1 + T) * C) * (mixedBracket k eta * Real.exp (-(lam * mixedBracket k eta ^ s)))
        ≤ ((1 + T) * C) *
            (gevreyTailConst (lam / 2) s 1 * Real.exp (-(lam / 2 * mixedBracket k eta ^ s))) :=
          mul_le_mul_of_nonneg_left habsorb hcoef
      _ = (1 + T) * C * gevreyTailConst (lam / 2) s 1 *
            Real.exp (-(lam / 2 * mixedBracket k eta ^ s)) := by ring

/-! ## The equilibrium itself -/

/-- **The equilibrium's zeroth moment is Gevrey.**  Same mechanism as its gradient below, without
the bracket power: only the zero mode carries content, and there the linear exponential decay
`e^{−λ₀‖ξ‖}` converts to `e^{λ₀}e^{−λ₀⟨ξ⟩^s}`.

This is what makes the *equilibrium's own* double inversion — the function `f⁰(v)` of
`cleanLD.tex`'s initial datum — a `C¹` function of the velocity, which the classical solution's
`∇_v` slot needs. -/
theorem hasMixedGevreyDecay_f0Zero {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {C_f0 lam0 s : ℝ} (hlam0 : 0 < lam0) (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C_f0)
    (hf0hom : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ eta : EuclideanSpace ℝ (Fin d), f0 alpha k eta = 0)
    (hf0cont : Continuous (f0 0 0))
    (hf0dec : ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖f0 0 0 eta‖ ≤ C_f0 * Real.exp (-(lam0 * ‖eta‖))) :
    HasMixedGevreyDecay (f0 0) (C_f0 * Real.exp lam0) lam0 s where
  lam_pos := hlam0
  s_pos := hs
  fiber_cont := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact hf0cont
    · have hfun : f0 0 k = fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ) :=
        funext fun eta => hf0hom 0 k hk eta
      rw [hfun]
      exact continuous_const
  norm_le := by
    intro k eta
    have hRHSnn : (0 : ℝ) ≤ C_f0 * Real.exp lam0 *
        Real.exp (-(lam0 * mixedBracket k eta ^ s)) :=
      mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le
    by_cases hk : k = 0
    · subst hk
      have hjbr : mixedBracket (0 : LatticeVec d) eta = jbr eta := mixedBracket_zero_left eta
      have hexp : Real.exp (-(lam0 * ‖eta‖))
          ≤ Real.exp lam0 * Real.exp (-(lam0 * jbr eta ^ s)) :=
        exp_neg_mul_norm_le_exp_neg_mul_jbr_rpow hlam0.le hs1 eta
      rw [hjbr]
      calc ‖f0 0 0 eta‖ ≤ C_f0 * Real.exp (-(lam0 * ‖eta‖)) := hf0dec eta
        _ ≤ C_f0 * (Real.exp lam0 * Real.exp (-(lam0 * jbr eta ^ s))) :=
            mul_le_mul_of_nonneg_left hexp hC
        _ = C_f0 * Real.exp lam0 * Real.exp (-(lam0 * jbr eta ^ s)) := by ring
    · rw [hf0hom 0 k hk eta, norm_zero]
      exact hRHSnn

/-! ## The equilibrium velocity gradient -/

/-- The Gevrey amplitude of `gradVCoeff f⁰ 0 j`: the equilibrium's own amplitude, one bracket
power absorbed at half its rate, times the `e^{λ₀}` cost of turning linear exponential decay into
bracket decay. -/
def gradVGevreyConst (C_f0 lam0 s : ℝ) : ℝ :=
  C_f0 * Real.exp lam0 * gevreyTailConst (lam0 / 2) s 1

theorem gradVGevreyConst_nonneg {C_f0 lam0 s : ℝ} (hC : 0 ≤ C_f0) (hlam0 : 0 < lam0)
    (hs : 0 < s) : 0 ≤ gradVGevreyConst C_f0 lam0 s := by
  have hpos : 0 < gevreyTailConst (lam0 / 2) s 1 :=
    gevreyTailConst_pos (by linarith) hs zero_le_one
  exact mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) hpos.le

/-- **The equilibrium's velocity gradient is Gevrey**, at half the equilibrium rate.

Only the zero mode carries content (`hf0hom`), and there `mixedBracket 0 η = ⟨η⟩`, so the linear
decay hypothesis `‖f̂⁰₀(0,ξ)‖ ≤ C_{f⁰}e^{−λ₀‖ξ‖}` — exactly what
`EpsilonLimitEquationSetup.norm_f0_zeroMode_exp_le` supplies — converts to bracket form and absorbs
the factor `η_j`.

`hs1 : s ≤ 1` is genuinely needed: `⟨ξ⟩^s ≤ 1 + ‖ξ‖` fails for `s > 1`. -/
theorem hasMixedGevreyDecay_gradVCoeff {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    {C_f0 lam0 s : ℝ} (hlam0 : 0 < lam0) (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C_f0)
    (hf0hom : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
      ∀ eta : EuclideanSpace ℝ (Fin d), f0 alpha k eta = 0)
    (hf0cont : Continuous (f0 0 0))
    (hf0dec : ∀ eta : EuclideanSpace ℝ (Fin d),
      ‖f0 0 0 eta‖ ≤ C_f0 * Real.exp (-(lam0 * ‖eta‖))) (j : Fin d) :
    HasMixedGevreyDecay (gradVCoeff f0 0 j) (gradVGevreyConst C_f0 lam0 s) (lam0 / 2) s where
  lam_pos := by linarith
  s_pos := hs
  fiber_cont := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hcoord : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => ((eta j : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ => ℝ) j)
      have hfun : gradVCoeff f0 0 j 0
          = fun eta : EuclideanSpace ℝ (Fin d) =>
              Complex.I * ((eta j : ℝ) : ℂ) * f0 0 0 eta := by
        funext eta
        rw [gradVCoeff_apply]
        have hzero : ((0 : Fin d → ℕ) j : ℂ) = 0 := by norm_num
        rw [hzero]
        ring
      rw [hfun]
      exact (continuous_const.mul hcoord).mul hf0cont
    · have hfun : gradVCoeff f0 0 j k
          = fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ) := by
        funext eta
        rw [gradVCoeff_apply, hf0hom 0 k hk eta, hf0hom (0 - Pi.single j 1) k hk eta]
        ring
      rw [hfun]
      exact continuous_const
  norm_le := by
    intro k eta
    have hRHSnn : (0 : ℝ) ≤ gradVGevreyConst C_f0 lam0 s *
        Real.exp (-(lam0 / 2 * mixedBracket k eta ^ s)) :=
      mul_nonneg (gradVGevreyConst_nonneg hC hlam0 hs) (Real.exp_pos _).le
    by_cases hk : k = 0
    · subst hk
      have hbase := norm_gradVCoeff_zero_le_of_decay (f0 := f0) (C_f0 := C_f0) (lam0 := lam0)
        hf0dec j eta
      have hjbr : mixedBracket (0 : LatticeVec d) eta = jbr eta := mixedBracket_zero_left eta
      have hexp : Real.exp (-(lam0 * ‖eta‖))
          ≤ Real.exp lam0 * Real.exp (-(lam0 * jbr eta ^ s)) :=
        exp_neg_mul_norm_le_exp_neg_mul_jbr_rpow hlam0.le hs1 eta
      have hnorm : ‖eta‖ ≤ jbr eta := norm_le_jbr eta
      have hjnn : (0 : ℝ) ≤ jbr eta := (jbr_pos eta).le
      have hstep1 : ‖gradVCoeff f0 0 j 0 eta‖
          ≤ jbr eta * (C_f0 * (Real.exp lam0 * Real.exp (-(lam0 * jbr eta ^ s)))) := by
        refine hbase.trans ?_
        refine mul_le_mul hnorm ?_ (by positivity) hjnn
        exact mul_le_mul_of_nonneg_left hexp hC
      have habsorb : jbr eta ^ (1 : ℝ) * Real.exp (-(2 * (lam0 / 2) * jbr eta ^ s))
          ≤ gevreyTailConst (lam0 / 2) s 1 * Real.exp (-(lam0 / 2 * jbr eta ^ s)) :=
        rpow_mul_exp_neg_two_mul_rpow_le (by linarith) hs zero_le_one hjnn
      rw [Real.rpow_one, show (2 : ℝ) * (lam0 / 2) = lam0 by ring] at habsorb
      rw [hjbr, gradVGevreyConst]
      have hfac : jbr eta * (C_f0 * (Real.exp lam0 * Real.exp (-(lam0 * jbr eta ^ s))))
          = (C_f0 * Real.exp lam0) * (jbr eta * Real.exp (-(lam0 * jbr eta ^ s))) := by ring
      refine hstep1.trans ?_
      rw [hfac]
      have hcoef : (0 : ℝ) ≤ C_f0 * Real.exp lam0 := mul_nonneg hC (Real.exp_pos _).le
      calc (C_f0 * Real.exp lam0) * (jbr eta * Real.exp (-(lam0 * jbr eta ^ s)))
          ≤ (C_f0 * Real.exp lam0) *
              (gevreyTailConst (lam0 / 2) s 1 * Real.exp (-(lam0 / 2 * jbr eta ^ s))) :=
            mul_le_mul_of_nonneg_left habsorb hcoef
        _ = C_f0 * Real.exp lam0 * gevreyTailConst (lam0 / 2) s 1 *
              Real.exp (-(lam0 / 2 * jbr eta ^ s)) := by ring
    · have hzero : gradVCoeff f0 0 j k eta = 0 := by
        rw [gradVCoeff_apply, hf0hom 0 k hk eta, hf0hom (0 - Pi.single j 1) k hk eta]
        ring
      rw [hzero, norm_zero]
      exact hRHSnn

end

end Limit

end LandauDamping
