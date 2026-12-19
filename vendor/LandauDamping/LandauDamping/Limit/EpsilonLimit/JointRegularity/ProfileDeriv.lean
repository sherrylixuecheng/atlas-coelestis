import LandauDamping.Limit.EpsilonLimit.JointRegularity.Continuity

/-!
# R8 Stage 2c — the two frequency-side derivatives of the inversion

The double inversion carries two differentiations, and both are Fourier multipliers rather than
analysis:

* differentiating the position character `e_k(z)` pulls down `i k` — the derivative of the lattice
  series is again a lattice series, with one extra factor of `|k|` in every term
  (`HasMixedGevreyDecay.hasFDerivAt_latticeProfile`);
* differentiating the velocity character `e^{i⟪η,v⟫}` pulls down `i η`
  (`hasFDerivAt_velocityMode`).

Both cost the *same* joint Gevrey hypothesis Stage 1 already runs on, because a polynomial factor
is absorbed by half the exponential: `summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow` on
the lattice side and `integrable_pow_norm_mul_exp_neg_mul_jbr_rpow` (already landed, at `n = 1`) on
the velocity side.  Neither is a new estimate; they are the Stage-1 tails read one order lower.

## Why the `k`-series may be differentiated termwise

`hasFDerivAt_tsum` — a summable bound on the *derivatives*, plus convergence at one point, gives
differentiability of the sum with the termwise derivative and no continuity hypothesis at all.  The
summable bound is `latticeTermFDerivBound`, free of the position `z` and of the velocity frequency
`η` exactly as `latticeTermBound` is; the extra `|k|` is paid for by `exp_neg_mul_rpow_le_rpow_neg`
at the lattice order `d + 2` instead of `d + 1`.

## The `2π` convention, again

The multiplier is `iη` and `ik`, **not** `2πiη` and `2πik`: `velocityMode` and `fourierMode` are
this repo's `2π`-free characters, pinned in `ClassicalReconstruction/Synthesis.lean` and
`Base/FieldTrace/Field.lean`.  That is the same normalization `Nonlinear.dtSymbol` uses, which is
what will make Stage 4's term-by-term comparison against the coefficient equation possible at all.

## Scope

**Position and velocity only.**  Nothing here differentiates in the time: that needs a decay bound
on `∂_t â₀ = unregProfileRhs`, which is `JointRegularity/RhsDecay.lean` and is spent in
`JointRegularity/TimeDeriv.lean`.  The `|k|`-weighted lattice sum
`summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow` proved below is reused there unchanged,
as the internal-mode sum of the shear.

Interval and regime: every coefficient field in `HasMixedGevreyDecay`, every position, every
velocity frequency, every velocity.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## A lattice sum with one polynomial factor -/

/-- **`∑_{k ∈ ℤ^d} |k|·e^{-c⟨k⟩^s} < ∞`.**  One polynomial factor costs one extra order in the
comparison: `exp_neg_mul_rpow_le_rpow_neg` at `q = d + 2` leaves `⟨k⟩^{-(d+1)}` after the factor
`⟨k⟩ ≥ |k|` is spent, and `d + 1 > d` is the landed lattice `p`-series threshold.

This is the lattice-side price of differentiating the reconstruction in the position, and it is the
only new summability fact Stage 2 needs. -/
theorem summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) :
    Summable (fun k : LatticeVec d =>
      latticeNorm k * Real.exp (-(c * latticeBracket k ^ s))) := by
  have hd : (d : ℝ) < (d : ℝ) + 1 := by linarith
  have hq : (0 : ℝ) ≤ (d : ℝ) + 2 := by positivity
  have hsum : Summable (fun k : LatticeVec d =>
      gevreyTailConst c s ((d : ℝ) + 2) * latticeBracket k ^ (-((d : ℝ) + 1))) :=
    (summable_latticeBracket_rpow_neg_of_lt (d := d) hd).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (latticeNorm_nonneg k) (Real.exp_pos _).le) (fun k => ?_) hsum
  have hbr : (0 : ℝ) < latticeBracket k :=
    lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
  have hexp := exp_neg_mul_rpow_le_rpow_neg hc hs hq hbr
  have hpow : latticeBracket k * latticeBracket k ^ (-((d : ℝ) + 2))
      = latticeBracket k ^ (-((d : ℝ) + 1)) := by
    nth_rewrite 1 [show latticeBracket k = latticeBracket k ^ (1 : ℝ) from (Real.rpow_one _).symm]
    rw [← Real.rpow_add hbr]
    ring_nf
  calc latticeNorm k * Real.exp (-(c * latticeBracket k ^ s))
      ≤ latticeBracket k * (gevreyTailConst c s ((d : ℝ) + 2)
          * latticeBracket k ^ (-((d : ℝ) + 2))) :=
        mul_le_mul (latticeNorm_le_latticeBracket k) hexp (Real.exp_pos _).le hbr.le
    _ = gevreyTailConst c s ((d : ℝ) + 2)
          * (latticeBracket k * latticeBracket k ^ (-((d : ℝ) + 2))) := by ring
    _ = gevreyTailConst c s ((d : ℝ) + 2) * latticeBracket k ^ (-((d : ℝ) + 1)) := by
        rw [hpow]

/-! ## The velocity character's derivative -/

/-- The velocity-frequency functional `v ↦ ⟪η, v⟫`, complexified — the linear map the velocity
character differentiates through. -/
def velocityInnerCLM (eta : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ eta)

@[simp] theorem velocityInnerCLM_apply (eta v : EuclideanSpace ℝ (Fin d)) :
    velocityInnerCLM eta v = ((⟪eta, v⟫ : ℝ) : ℂ) := by
  rw [velocityInnerCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply]

/-- The functional's operator norm is at most `‖η‖` — Cauchy–Schwarz, the complexification being
isometric. -/
theorem norm_velocityInnerCLM_le (eta : EuclideanSpace ℝ (Fin d)) :
    ‖velocityInnerCLM eta‖ ≤ ‖eta‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg eta) (fun v => ?_)
  rw [velocityInnerCLM_apply, Complex.norm_real, Real.norm_eq_abs]
  exact abs_real_inner_le_norm eta v

/-- The frequency functional is continuous in the frequency — the measurability input of the
derivative integrand. -/
theorem continuous_velocityInnerCLM :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => velocityInnerCLM eta) := by
  have hfun : (fun eta : EuclideanSpace ℝ (Fin d) => velocityInnerCLM eta)
      = fun eta : EuclideanSpace ℝ (Fin d) =>
          (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ ℂ Complex.ofRealCLM)
            (innerSL ℝ eta) := rfl
  rw [hfun]
  exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℝ ℂ
    Complex.ofRealCLM).continuous.comp (innerSL ℝ).continuous

/-- **The velocity character's Fréchet derivative**: `D_v e^{i⟪η,v⟫} = e^{i⟪η,v⟫}·i·⟪η,·⟫`.

The `2π`-free convention of `ClassicalReconstruction/Synthesis.lean` is what makes the multiplier
exactly `iη` and not `2πiη`. -/
theorem hasFDerivAt_velocityMode (eta v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => velocityMode eta w)
      (velocityMode eta v • (Complex.I • velocityInnerCLM eta)) v := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin d) => velocityMode eta w)
      = fun w : EuclideanSpace ℝ (Fin d) => Complex.exp (Complex.I * velocityInnerCLM eta w) := by
    funext w
    rw [velocityMode_def, velocityInnerCLM_apply]
  rw [hfun]
  have h := ((velocityInnerCLM eta).hasFDerivAt.const_mul Complex.I).cexp (x := v)
  rw [velocityInnerCLM_apply] at h
  exact h

/-- The velocity character's derivative has norm at most `‖η‖` — the polynomial weight the
velocity-side integrability has to pay for, and does (`integrable_pow_norm_mul_exp_neg_mul_jbr_rpow`
at `n = 1`). -/
theorem norm_velocityModeFDeriv_le (eta v : EuclideanSpace ℝ (Fin d)) :
    ‖velocityMode eta v • (Complex.I • velocityInnerCLM eta)‖ ≤ ‖eta‖ := by
  rw [norm_smul, norm_velocityMode, one_mul, norm_smul, Complex.norm_I, one_mul]
  exact norm_velocityInnerCLM_le eta

/-! ## The position character's derivative, packaged -/

/-- The Fréchet derivative of the position character `e_k` at `z`, as a named continuous linear
map: `D e_k(z) = e_k(z)·i·(k · −)`.  It is the closed form of `hasFDerivAt_fourierMode`. -/
def fourierModeFDeriv (k : LatticeVec d) (z : X d) : X d →L[ℝ] ℂ :=
  (fourierModeNormalization d : ℂ) •
    (Complex.exp (Complex.I * realDotCLMC k z) • (Complex.I • realDotCLMC k))

theorem hasFDerivAt_fourierMode' (k : LatticeVec d) (z : X d) :
    HasFDerivAt (fun y : X d => fourierMode k y) (fourierModeFDeriv k z) z :=
  hasFDerivAt_fourierMode k z

/-- **`‖D e_k(z)‖ ≤ (2π)^{-d/2}·√d·|k|`, uniformly in `z`.**  The `√d` is the operator norm of
`y ↦ k·y` on the sup-normed `X d` (`norm_realDotCLM_le`) and is not an artefact; the exponential
factor is unimodular. -/
theorem norm_fourierModeFDeriv_le (k : LatticeVec d) (z : X d) :
    ‖fourierModeFDeriv k z‖ ≤ fourierModeNormalization d * (Cdim d * latticeNorm k) := by
  have hnn : (0 : ℝ) ≤ fourierModeNormalization d * (Cdim d * latticeNorm k) :=
    mul_nonneg (fourierModeNormalization_nonneg d)
      (mul_nonneg (Cdim_nonneg d) (latticeNorm_nonneg k))
  refine ContinuousLinearMap.opNorm_le_bound _ hnn (fun y => ?_)
  have hexp : ‖Complex.exp (Complex.I * ((mixedIntRealDot k z : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  have happ : fourierModeFDeriv k z y
      = (fourierModeNormalization d : ℂ) *
          (Complex.exp (Complex.I * ((mixedIntRealDot k z : ℝ) : ℂ)) *
            (Complex.I * ((mixedIntRealDot k y : ℝ) : ℂ))) := by
    simp only [fourierModeFDeriv, ContinuousLinearMap.smul_apply, smul_eq_mul, realDotCLMC_apply]
  have hdot : |mixedIntRealDot k y| ≤ Cdim d * latticeNorm k * ‖y‖ := by
    have h1 := (realDotCLM k).le_opNorm y
    have h2 := norm_realDotCLM_le k
    rw [realDotCLM_apply, Real.norm_eq_abs] at h1
    have h3 : ‖realDotCLM k‖ * ‖y‖ ≤ Cdim d * latticeNorm k * ‖y‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
    linarith
  calc ‖fourierModeFDeriv k z y‖
      = fourierModeNormalization d * |mixedIntRealDot k y| := by
        rw [happ]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (fourierModeNormalization_nonneg d), Complex.norm_I, hexp, one_mul]
    _ ≤ fourierModeNormalization d * (Cdim d * latticeNorm k * ‖y‖) :=
        mul_le_mul_of_nonneg_left hdot (fourierModeNormalization_nonneg d)
    _ = fourierModeNormalization d * (Cdim d * latticeNorm k) * ‖y‖ := by ring

/-- The position character's derivative is continuous in the position. -/
theorem continuous_fourierModeFDeriv (k : LatticeVec d) :
    Continuous (fun z : X d => fourierModeFDeriv k z) := by
  unfold fourierModeFDeriv
  have he : Continuous (fun z : X d => Complex.exp (Complex.I * realDotCLMC k z)) :=
    Complex.continuous_exp.comp (continuous_const.fun_mul (realDotCLMC k).continuous)
  exact (he.fun_smul continuous_const).fun_const_smul (fourierModeNormalization d : ℂ)

/-! ## The differentiated lattice series -/

/-- The `z`- and `η`-free majorant of the `k`-th term of the differentiated lattice series. -/
def latticeTermFDerivBound (C lam s : ℝ) (d : ℕ) (k : LatticeVec d) : ℝ :=
  fourierModeNormalization d * (Cdim d * latticeNorm k) * C *
    Real.exp (-(lam / 2 * latticeBracket k ^ s))

/-- The total mass of the differentiated majorant — the constant of
`HasMixedGevreyDecay.norm_latticeProfileFDeriv_le`. -/
def latticeProfileFDerivConst (C lam s : ℝ) (d : ℕ) : ℝ :=
  ∑' k : LatticeVec d, latticeTermFDerivBound C lam s d k

/-- The differentiated majorant is summable — the `|k|`-weighted lattice sum
`summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow`, scaled.  Stated from the two positivity
facts alone, so that the joint-in-time statements can use it over a possibly empty parameter
set. -/
theorem summable_latticeTermFDerivBound_of_pos {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (C : ℝ) :
    Summable (latticeTermFDerivBound C lam s d) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith
  have h := summable_latticeNorm_mul_exp_neg_mul_latticeBracket_rpow (d := d) hlam2 hs
  refine (h.mul_left (fourierModeNormalization d * Cdim d * C)).congr (fun k => ?_)
  rw [latticeTermFDerivBound]
  ring

/-- **The `z`-derivative of the lattice series**, termwise: `∑_k a(k,η)·D e_k(z)`. -/
def latticeProfileFDeriv (a : MixedCoeffField d d) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) : X d →L[ℝ] ℂ :=
  ∑' k : LatticeVec d, a k eta • fourierModeFDeriv k z

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- Each term of the differentiated series is bounded by the majorant, uniformly in `z` and in `η`
— the `η`-slot of the joint weight discarded against `1`, exactly as in `norm_latticeTerm_le`. -/
theorem norm_latticeTermFDeriv_le (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) (k : LatticeVec d) :
    ‖a k eta • fourierModeFDeriv k z‖ ≤ latticeTermFDerivBound C lam s d k := by
  have hjbr : (0 : ℝ) < jbr eta ^ s := Real.rpow_pos_of_pos (jbr_pos eta) s
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hle1 : Real.exp (-(lam / 2 * jbr eta ^ s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hstep : ‖a k eta‖ ≤ C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) := by
    refine (h.norm_le_split k eta).trans ?_
    have hmul : Real.exp (-(lam / 2 * latticeBracket k ^ s))
          * Real.exp (-(lam / 2 * jbr eta ^ s))
        ≤ Real.exp (-(lam / 2 * latticeBracket k ^ s)) * 1 :=
      mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
    calc C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
          * Real.exp (-(lam / 2 * jbr eta ^ s)))
        ≤ C * (Real.exp (-(lam / 2 * latticeBracket k ^ s)) * 1) :=
          mul_le_mul_of_nonneg_left hmul h.const_nonneg
      _ = C * Real.exp (-(lam / 2 * latticeBracket k ^ s)) := by ring
  rw [norm_smul]
  calc ‖a k eta‖ * ‖fourierModeFDeriv k z‖
      ≤ (C * Real.exp (-(lam / 2 * latticeBracket k ^ s)))
          * (fourierModeNormalization d * (Cdim d * latticeNorm k)) :=
        mul_le_mul hstep (norm_fourierModeFDeriv_le k z) (norm_nonneg _)
          (mul_nonneg h.const_nonneg (Real.exp_pos _).le)
    _ = latticeTermFDerivBound C lam s d k := by rw [latticeTermFDerivBound]; ring

/-- **The lattice series may be differentiated termwise in the position.**

`hasFDerivAt_tsum` at the majorant `latticeTermFDerivBound`: a summable bound on the derivatives
plus convergence at one point.  No continuity hypothesis enters — this is the same
"uniform convergence of derivatives" mechanism P15e's Stage D′ used in the time slot, here in the
position slot. -/
theorem hasFDerivAt_latticeProfile (h : HasMixedGevreyDecay a C lam s)
    (eta : EuclideanSpace ℝ (Fin d)) (z : X d) :
    HasFDerivAt (fun y : X d => latticeProfile a y eta) (latticeProfileFDeriv a z eta) z := by
  refine hasFDerivAt_tsum
    (u := latticeTermFDerivBound C lam s d)
    (f := fun (k : LatticeVec d) (y : X d) => a k eta * fourierMode k y)
    (f' := fun (k : LatticeVec d) (y : X d) => a k eta • fourierModeFDeriv k y)
    (summable_latticeTermFDerivBound_of_pos h.lam_pos h.s_pos C)
    (fun k y => (hasFDerivAt_fourierMode' k y).const_mul (a k eta))
    (fun k y => h.norm_latticeTermFDeriv_le y eta k)
    (x₀ := z) (h.summable_latticeTerm z eta) z

/-- The differentiated series obeys the same Gevrey majorant in the velocity frequency as the
series itself, with the constant enlarged by the `|k|`-weighted lattice sum. -/
theorem norm_latticeProfileFDeriv_le (h : HasMixedGevreyDecay a C lam s) (z : X d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ‖latticeProfileFDeriv a z eta‖
      ≤ latticeProfileFDerivConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hsumB : Summable (latticeTermFDerivBound C lam s d) :=
    summable_latticeTermFDerivBound_of_pos h.lam_pos h.s_pos C
  have hterm : ∀ k : LatticeVec d, ‖a k eta • fourierModeFDeriv k z‖
      ≤ latticeTermFDerivBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
    intro k
    rw [norm_smul]
    calc ‖a k eta‖ * ‖fourierModeFDeriv k z‖
        ≤ (C * (Real.exp (-(lam / 2 * latticeBracket k ^ s))
              * Real.exp (-(lam / 2 * jbr eta ^ s))))
            * (fourierModeNormalization d * (Cdim d * latticeNorm k)) :=
          mul_le_mul (h.norm_le_split k eta) (norm_fourierModeFDeriv_le k z) (norm_nonneg _)
            (mul_nonneg h.const_nonneg (by positivity))
      _ = latticeTermFDerivBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
          rw [latticeTermFDerivBound]; ring
  have hsumNorm : Summable (fun k : LatticeVec d => ‖a k eta • fourierModeFDeriv k z‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => h.norm_latticeTermFDeriv_le z eta k)
      hsumB
  calc ‖latticeProfileFDeriv a z eta‖
      ≤ ∑' k : LatticeVec d, ‖a k eta • fourierModeFDeriv k z‖ :=
        norm_tsum_le_tsum_norm hsumNorm
    _ ≤ ∑' k : LatticeVec d,
          latticeTermFDerivBound C lam s d k * Real.exp (-(lam / 2 * jbr eta ^ s)) :=
        hsumNorm.tsum_le_tsum hterm (hsumB.mul_right _)
    _ = latticeProfileFDerivConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) := by
        rw [tsum_mul_right, latticeProfileFDerivConst]

/-- The differentiated series is continuous in the velocity frequency, at each fixed position —
the measurability input of the parametric-integral step. -/
theorem continuous_latticeProfileFDeriv_freq (h : HasMixedGevreyDecay a C lam s) (z : X d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => latticeProfileFDeriv a z eta) :=
  continuous_tsum (fun k => (h.fiber_cont k).smul continuous_const)
    (summable_latticeTermFDerivBound_of_pos h.lam_pos h.s_pos C)
    (fun k eta => h.norm_latticeTermFDeriv_le z eta k)

/-- The differentiated series is continuous in the position, at each fixed velocity frequency —
the companion of `continuous_latticeProfile_pos`, and what makes the space derivative of the
reconstruction continuous at a frozen time. -/
theorem continuous_latticeProfileFDeriv_pos (h : HasMixedGevreyDecay a C lam s)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : X d => latticeProfileFDeriv a z eta) :=
  continuous_tsum (fun k => (continuous_fourierModeFDeriv k).fun_const_smul (a k eta))
    (summable_latticeTermFDerivBound_of_pos h.lam_pos h.s_pos C)
    (fun k z => h.norm_latticeTermFDeriv_le z eta k)

end HasMixedGevreyDecay

/-! ## The differentiated series, jointly in time and position -/

/-- **The differentiated `k`-series is jointly continuous in the time and the position.**  Same
uniform-`tsum` argument as `continuousOn_latticeProfile_prod`, at the differentiated majorant; it
is what makes the reconstruction's position derivative jointly continuous in all three variables. -/
theorem continuousOn_latticeProfileFDeriv_prod {A : ℝ → MixedCoeffField d d} {C lam s : ℝ}
    {S : Set ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hcont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => A t k eta) S)
    (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun p : ℝ × X d => latticeProfileFDeriv (A p.1) p.2 eta)
      (S ×ˢ (Set.univ : Set (X d))) := by
  classical
  have hsum : Summable (latticeTermFDerivBound C lam s d) :=
    summable_latticeTermFDerivBound_of_pos hlam hs C
  have hbnd : ∀ k : LatticeVec d, ∀ p ∈ S ×ˢ (Set.univ : Set (X d)),
      ‖A p.1 k eta • fourierModeFDeriv k p.2‖ ≤ latticeTermFDerivBound C lam s d k := by
    intro k p hp
    exact (hdec p.1 hp.1).norm_latticeTermFDeriv_le p.2 eta k
  have huc := tendstoUniformlyOn_tsum (f := fun (k : LatticeVec d) (p : ℝ × X d) =>
      A p.1 k eta • fourierModeFDeriv k p.2) hsum hbnd
  refine huc.continuousOn ((Filter.Eventually.of_forall fun L => ?_).frequently)
  refine continuousOn_finsetSum L (fun k _ => ?_)
  have h1 : ContinuousOn (fun p : ℝ × X d => A p.1 k eta) (S ×ˢ (Set.univ : Set (X d))) :=
    (hcont k eta).comp continuousOn_fst (fun p hp => hp.1)
  have h2 : Continuous (fun p : ℝ × X d => fourierModeFDeriv k p.2) :=
    (continuous_fourierModeFDeriv k).comp continuous_snd
  exact h1.smul h2.continuousOn

end

end Limit

end LandauDamping
