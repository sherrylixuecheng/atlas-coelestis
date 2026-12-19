import LandauDamping.Limit.EpsilonLimit.JointRegularity.ProfileDeriv

/-!
# R8 Stage 2d — the reconstruction is `C¹` in `(x, v)` **jointly**, with the derivative continuous
in `(t, x, v)`

Stage 1 proved `F(t, x, ·)` smooth and `F(t, ·, v)` continuous, each at the other variable frozen.
Neither says anything about the pair: a function can be `C^∞` along every line through a point and
fail to be differentiable there.  This module produces the genuine joint Fréchet derivative in the
space variables

    D_{(x,v)} F(t, x, v) ∈ (X d × ℝ^d) →L[ℝ] ℂ ,

as one parametric-integral statement, and then shows it is continuous in **all three** variables.

## The mechanism

The integrand of the velocity inversion is a product of one factor per space variable,

    (z, v) ↦ latticeProfile a z η · e^{i⟪η,v⟫} ,

so its joint derivative is the Leibniz sum of the two frequency multipliers of
`ProfileDeriv.lean`: `ik` on the position slot (through the differentiated lattice series) and `iη`
on the velocity slot.  The whole content is then

* `hasFDerivAt_integral_of_dominated_of_fderiv_le` — differentiation under the `η`-integral against
  the `(z, v)`-free majorant `derivBound`, whose two summands are the `n = 0` and `n = 1` velocity
  moments of the Gevrey profile, both landed; and
* `MeasureTheory.continuousOn_of_dominated` again for the continuity of the derivative, against the
  same majorant, with the jointly continuous integrand supplied by
  `continuousOn_latticeProfileFDeriv_prod`.

No new estimate and no new hypothesis: every statement below runs on exactly the
`HasMixedGevreyDecay` data Stage 1 already discharges at the landed `ε`-limit, plus the
horizon-uniform pair of `JointRegularity/Uniform.lean` for the statements that quantify over the
time.

## What is deliberately absent from *this* file

The **time** derivative.  `∂_t F` differentiates under the same sum and integral in `t`, which needs
a pointwise decay bound on `∂_t â₀ = unregProfileRhs`; that bound is `JointRegularity/RhsDecay.lean`
and the differentiation is `JointRegularity/TimeDeriv.lean`, which redoes the two interchanges of
this module in the single variable `(t, x, v)` rather than composing them slot by slot (separate
differentiability in `t` and in `(x, v)` would not give joint `C¹`).  So the conclusion here is `C¹`
in `(x, v)` with the derivative jointly continuous in `(t, x, v)`; the joint `C¹_{t,x,v}` statement
is proved there, not here.

Interval and regime: every coefficient field of `HasMixedGevreyDecay` for the fixed-time
statements; a parameter set `S` carrying one Gevrey pair for the joint ones.  Every position, every
velocity.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox PeriodicSynthesis
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The differentiated integrand -/

/-- **The joint `(z, v)`-derivative of the inversion's integrand**, by Leibniz: the velocity
multiplier `iη` on the velocity slot plus the differentiated lattice series on the position slot.

Regime: every `a`, `η`, `(z, v)`.  Junk (`0`) wherever the differentiated series fails to converge;
`HasMixedGevreyDecay` is what makes it converge. -/
def profileIntegrandFDeriv (a : MixedCoeffField d d) (eta : EuclideanSpace ℝ (Fin d))
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  latticeProfile a p.1 eta •
      ((velocityMode eta p.2 • (Complex.I • velocityInnerCLM eta)).comp
        (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))))
    + velocityMode eta p.2 •
      ((latticeProfileFDeriv a p.1 eta).comp
        (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))))

/-- The `(z, v)`-free majorant of the differentiated integrand: the `n = 1` and `n = 0` velocity
moments of the Gevrey profile, with the two lattice constants of Stage 1 and `ProfileDeriv`. -/
def derivBound (C lam s : ℝ) (d : ℕ) (eta : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (latticeProfileConst C lam s d * ‖eta‖ + latticeProfileFDerivConst C lam s d) *
    Real.exp (-(lam / 2 * jbr eta ^ s))

/-- The majorant is integrable: it is a sum of the two landed Gevrey velocity moments. -/
theorem integrable_derivBound {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (C : ℝ) :
    Integrable (derivBound C lam s d) volume := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith
  have h1 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileConst C lam s d * (‖eta‖ ^ 1 * Real.exp (-(lam / 2 * jbr eta ^ s)))) volume :=
    (integrable_pow_norm_mul_exp_neg_mul_jbr_rpow (d := d) hlam2 hs 1).const_mul _
  have h0 : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileFDerivConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s))) volume :=
    (integrable_exp_neg_mul_jbr_rpow (d := d) hlam2 hs).const_mul _
  refine (h1.add h0).congr (Filter.Eventually.of_forall fun eta => ?_)
  simp only [Pi.add_apply, derivBound, pow_one]
  ring

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- **The integrand is differentiable in `(z, v)` jointly**, with the Leibniz derivative
`profileIntegrandFDeriv`.  The position factor differentiates by
`hasFDerivAt_latticeProfile` (termwise in the lattice series) and the velocity factor by
`hasFDerivAt_velocityMode`; `HasFDerivAt.mul` assembles them. -/
theorem hasFDerivAt_profileIntegrand (h : HasMixedGevreyDecay a C lam s)
    (eta : EuclideanSpace ℝ (Fin d)) (p : X d × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        latticeProfile a q.1 eta * velocityMode eta q.2)
      (profileIntegrandFDeriv a eta p) p := by
  have h1 : HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) => latticeProfile a q.1 eta)
      ((latticeProfileFDeriv a p.1 eta).comp
        (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d)))) p :=
    (h.hasFDerivAt_latticeProfile eta p.1).comp p
      (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))).hasFDerivAt
  have h2 : HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) => velocityMode eta q.2)
      ((velocityMode eta p.2 • (Complex.I • velocityInnerCLM eta)).comp
        (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d)))) p :=
    (hasFDerivAt_velocityMode eta p.2).comp p
      (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))).hasFDerivAt
  exact h1.mul h2

/-- The differentiated integrand obeys the `(z, v)`-free majorant. -/
theorem norm_profileIntegrandFDeriv_le (h : HasMixedGevreyDecay a C lam s)
    (eta : EuclideanSpace ℝ (Fin d)) (p : X d × EuclideanSpace ℝ (Fin d)) :
    ‖profileIntegrandFDeriv a eta p‖ ≤ derivBound C lam s d eta := by
  have hvel : ‖(velocityMode eta p.2 • (Complex.I • velocityInnerCLM eta)).comp
      (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d)))‖ ≤ ‖eta‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hL := norm_velocityModeFDeriv_le eta p.2
    have hsnd := ContinuousLinearMap.norm_snd_le ℝ (X d) (EuclideanSpace ℝ (Fin d))
    calc ‖velocityMode eta p.2 • (Complex.I • velocityInnerCLM eta)‖
          * ‖ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))‖
        ≤ ‖eta‖ * 1 := by
          exact mul_le_mul hL hsnd (norm_nonneg _) (norm_nonneg _)
      _ = ‖eta‖ := mul_one _
  have hpos : ‖(latticeProfileFDeriv a p.1 eta).comp
      (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d)))‖
      ≤ ‖latticeProfileFDeriv a p.1 eta‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hfst := ContinuousLinearMap.norm_fst_le ℝ (X d) (EuclideanSpace ℝ (Fin d))
    calc ‖latticeProfileFDeriv a p.1 eta‖
          * ‖ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))‖
        ≤ ‖latticeProfileFDeriv a p.1 eta‖ * 1 :=
          mul_le_mul_of_nonneg_left hfst (norm_nonneg _)
      _ = ‖latticeProfileFDeriv a p.1 eta‖ := mul_one _
  have hP := h.norm_latticeProfile_le p.1 eta
  have hDP := h.norm_latticeProfileFDeriv_le p.1 eta
  have hstep : ‖profileIntegrandFDeriv a eta p‖
      ≤ ‖latticeProfile a p.1 eta‖ * ‖eta‖ + ‖latticeProfileFDeriv a p.1 eta‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_velocityMode, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hvel (norm_nonneg _)) hpos
  refine hstep.trans ?_
  have h1 : ‖latticeProfile a p.1 eta‖ * ‖eta‖
      ≤ latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s)) * ‖eta‖ :=
    mul_le_mul_of_nonneg_right hP (norm_nonneg _)
  rw [derivBound]
  nlinarith [hDP, h1]

/-- The differentiated integrand is continuous in the velocity frequency — the measurability input
of the parametric-integral theorem, in the operator-norm space `(X d × ℝ^d) →L[ℝ] ℂ`. -/
theorem continuous_profileIntegrandFDeriv_freq (h : HasMixedGevreyDecay a C lam s)
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => profileIntegrandFDeriv a eta p) := by
  have hvm : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => velocityMode eta p.2) :=
    continuous_velocityMode_freq p.2
  have h1 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile a p.1 eta •
        ((velocityMode eta p.2 • (Complex.I • velocityInnerCLM eta)).comp
          (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))))) := by
    refine (h.continuous_latticeProfile_freq p.1).smul ?_
    have hI : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => Complex.I • velocityInnerCLM eta) :=
      (continuous_const (y := Complex.I)).smul continuous_velocityInnerCLM
    exact (hvm.smul hI).clm_comp continuous_const
  have h2 : Continuous (fun eta : EuclideanSpace ℝ (Fin d) =>
      velocityMode eta p.2 •
        ((latticeProfileFDeriv a p.1 eta).comp
          (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))))) :=
    hvm.smul ((h.continuous_latticeProfileFDeriv_freq p.1).clm_comp continuous_const)
  exact h1.add h2

/-- The undifferentiated integrand is integrable in the velocity frequency, at each `(z, v)`. -/
theorem integrable_profileIntegrand (h : HasMixedGevreyDecay a C lam s)
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfile a p.1 eta * velocityMode eta p.2) volume := by
  have hlam2 : (0 : ℝ) < lam / 2 := by linarith [h.lam_pos]
  have hmaj : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      latticeProfileConst C lam s d * Real.exp (-(lam / 2 * jbr eta ^ s))) volume :=
    (integrable_exp_neg_mul_jbr_rpow (d := d) hlam2 h.s_pos).const_mul _
  refine Integrable.mono' hmaj
    (((h.continuous_latticeProfile_freq p.1).mul
      (continuous_velocityMode_freq p.2)).aestronglyMeasurable) ?_
  filter_upwards with eta
  rw [norm_mul, norm_velocityMode, mul_one]
  exact h.norm_latticeProfile_le p.1 eta

/-! ## The joint space derivative of the reconstruction -/

end HasMixedGevreyDecay

/-- **The joint `(x, v)`-derivative of the reconstruction**: the inversion of the differentiated
integrand, with the same `(2π)^{-d}` normalization. -/
def profileReconstructionFDeriv (a : MixedCoeffField d d)
    (p : X d × EuclideanSpace ℝ (Fin d)) : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
  (velocitySynthesisNormalization d : ℂ) •
    ∫ eta : EuclideanSpace ℝ (Fin d), profileIntegrandFDeriv a eta p

namespace HasMixedGevreyDecay

variable {a : MixedCoeffField d d} {C lam s : ℝ}

/-- **Blueprint Stage 2, the space-derivative half.**  The reconstruction is Fréchet differentiable
in the position and the velocity *jointly*, with derivative `profileReconstructionFDeriv`.

Differentiation under the integral sign, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, against
the `(z, v)`-free majorant `derivBound`.  This is a genuinely joint statement: it does **not**
follow from Stage 1's separate `v`-smoothness and `x`-continuity, and separate differentiability in
each of two variables never implies joint differentiability. -/
theorem hasFDerivAt_profileReconstruction (h : HasMixedGevreyDecay a C lam s)
    (p : X d × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) => profileReconstruction a q.1 q.2)
      (profileReconstructionFDeriv a p) p := by
  have hint : HasFDerivAt (fun q : X d × EuclideanSpace ℝ (Fin d) =>
      ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile a q.1 eta * velocityMode eta q.2)
      (∫ eta : EuclideanSpace ℝ (Fin d), profileIntegrandFDeriv a eta p) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := derivBound C lam s d) (s := (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))))
      (F' := fun (q : X d × EuclideanSpace ℝ (Fin d)) (eta : EuclideanSpace ℝ (Fin d)) =>
        profileIntegrandFDeriv a eta q)
      Filter.univ_mem
      (Filter.Eventually.of_forall fun q =>
        ((h.continuous_latticeProfile_freq q.1).mul
          (continuous_velocityMode_freq q.2)).aestronglyMeasurable)
      (h.integrable_profileIntegrand p)
      (h.continuous_profileIntegrandFDeriv_freq p).aestronglyMeasurable
      ?_ (integrable_derivBound h.lam_pos h.s_pos C) ?_
    · filter_upwards with eta q _
      exact h.norm_profileIntegrandFDeriv_le eta q
    · filter_upwards with eta q _
      exact h.hasFDerivAt_profileIntegrand eta q
  have hfun : (fun q : X d × EuclideanSpace ℝ (Fin d) => profileReconstruction a q.1 q.2)
      = fun q : X d × EuclideanSpace ℝ (Fin d) =>
          (velocitySynthesisNormalization d : ℂ) *
            ∫ eta : EuclideanSpace ℝ (Fin d), latticeProfile a q.1 eta * velocityMode eta q.2 := by
    funext q
    rw [profileReconstruction_def, velocitySynthesis_def]
  rw [hfun]
  exact hint.const_mul _

/-- The space derivative is continuous in `(x, v)` at a frozen time — the second half of `C¹`. -/
theorem continuous_profileReconstructionFDeriv (h : HasMixedGevreyDecay a C lam s) :
    Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => profileReconstructionFDeriv a p) := by
  have hint : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ∫ eta : EuclideanSpace ℝ (Fin d), profileIntegrandFDeriv a eta p) := by
    refine continuous_of_dominated (bound := derivBound C lam s d)
      (fun p => (h.continuous_profileIntegrandFDeriv_freq p).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun eta => h.norm_profileIntegrandFDeriv_le eta p)
      (integrable_derivBound h.lam_pos h.s_pos C) ?_
    filter_upwards with eta
    have hvm : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => velocityMode eta p.2) :=
      (continuous_velocityMode_pos eta).comp continuous_snd
    have h1 : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        latticeProfile a p.1 eta •
          ((velocityMode eta p.2 • (Complex.I • velocityInnerCLM eta)).comp
            (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))))) :=
      ((h.continuous_latticeProfile_pos eta).comp continuous_fst).smul
        ((hvm.smul continuous_const).clm_comp continuous_const)
    have h2 : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        velocityMode eta p.2 •
          ((latticeProfileFDeriv a p.1 eta).comp
            (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))))) :=
      hvm.smul (((h.continuous_latticeProfileFDeriv_pos eta).comp continuous_fst).clm_comp
        continuous_const)
    exact h1.add h2
  unfold profileReconstructionFDeriv
  exact (continuous_const (y := (velocitySynthesisNormalization d : ℂ))).smul hint

/-- **`F(t, ·, ·) ∈ C¹(T^d × ℝ^d)`, jointly.**  Differentiability everywhere
(`hasFDerivAt_profileReconstruction`) plus continuity of the derivative
(`continuous_profileReconstructionFDeriv`), through `contDiff_one_iff_fderiv`.

This is the joint space regularity blueprint Checkpoint 2 asks for in the `(x, v)` slots.  The `t`
slot is not here and is not claimed. -/
theorem contDiff_one_profileReconstruction (h : HasMixedGevreyDecay a C lam s) :
    ContDiff ℝ 1 (fun q : X d × EuclideanSpace ℝ (Fin d) => profileReconstruction a q.1 q.2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (h.hasFDerivAt_profileReconstruction p).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (fun q : X d × EuclideanSpace ℝ (Fin d) => profileReconstruction a q.1 q.2)
      = fun p : X d × EuclideanSpace ℝ (Fin d) => profileReconstructionFDeriv a p :=
    funext fun p => (h.hasFDerivAt_profileReconstruction p).fderiv
  rw [hfd]
  exact h.continuous_profileReconstructionFDeriv

end HasMixedGevreyDecay

/-! ## The derivative is jointly continuous in all three variables -/

set_option maxHeartbeats 4000000 in
/-- **The space derivative of the reconstruction is continuous in `(t, x, v)`.**

Dominated convergence in the operator-norm space `(X d × ℝ^d) →L[ℝ] ℂ`, against the same majorant
`derivBound`: the jointly continuous integrand comes from `continuousOn_latticeProfile_prod` and
`continuousOn_latticeProfileFDeriv_prod`.

Together with `hasFDerivAt_profileReconstruction` this is "`F` is `C¹` in the space variables,
locally uniformly in the time" — everything of blueprint Checkpoint 2 except its `∂_t` slot. -/
theorem continuousOn_profileReconstructionFDeriv_prod {A : ℝ → MixedCoeffField d d}
    {C lam s : ℝ} {S : Set ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hdec : ∀ t ∈ S, HasMixedGevreyDecay (A t) C lam s)
    (hcont : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ContinuousOn (fun t : ℝ => A t k eta) S) :
    ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
        profileReconstructionFDeriv (A p.1) (p.2.1, p.2.2))
      (S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  classical
  set Sp : Set (ℝ × X d × EuclideanSpace ℝ (Fin d)) :=
    S ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))) with hSp
  let toTX : ℝ × X d × EuclideanSpace ℝ (Fin d) → ℝ × X d := fun p => (p.1, p.2.1)
  have hmap : Set.MapsTo toTX Sp (S ×ˢ (Set.univ : Set (X d))) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hcontProj : Continuous toTX :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hint : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      ∫ eta : EuclideanSpace ℝ (Fin d),
        profileIntegrandFDeriv (A p.1) eta (p.2.1, p.2.2)) Sp := by
    refine continuousOn_of_dominated (bound := derivBound C lam s d)
      (fun p hp => ?_) (fun p hp => ?_) (integrable_derivBound hlam hs C) ?_
    · exact ((hdec p.1 hp.1).continuous_profileIntegrandFDeriv_freq
        (p.2.1, p.2.2)).aestronglyMeasurable
    · filter_upwards with eta
      exact (hdec p.1 hp.1).norm_profileIntegrandFDeriv_le eta (p.2.1, p.2.2)
    · filter_upwards with eta
      have hvm : Continuous (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          velocityMode eta p.2.2) :=
        (continuous_velocityMode_pos eta).comp (continuous_snd.comp continuous_snd)
      have hP : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          latticeProfile (A p.1) p.2.1 eta) Sp := by
        change ContinuousOn ((fun p : ℝ × X d => latticeProfile (A p.1) p.2 eta) ∘ toTX) Sp
        exact (continuousOn_latticeProfile_prod hlam hs hdec hcont eta).comp
          hcontProj.continuousOn hmap
      have hDP : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          latticeProfileFDeriv (A p.1) p.2.1 eta) Sp := by
        change ContinuousOn ((fun p : ℝ × X d => latticeProfileFDeriv (A p.1) p.2 eta) ∘ toTX) Sp
        exact (continuousOn_latticeProfileFDeriv_prod hlam hs hdec hcont eta).comp
          hcontProj.continuousOn hmap
      have h1 : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          latticeProfile (A p.1) p.2.1 eta •
            ((velocityMode eta p.2.2 • (Complex.I • velocityInnerCLM eta)).comp
              (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))))) Sp := by
        refine hP.smul ?_
        exact ((hvm.smul continuous_const).clm_comp continuous_const).continuousOn
      have h2 : ContinuousOn (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
          velocityMode eta p.2.2 •
            ((latticeProfileFDeriv (A p.1) p.2.1 eta).comp
              (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))))) Sp :=
        hvm.continuousOn.smul (hDP.clm_comp continuousOn_const)
      exact h1.add h2
  unfold profileReconstructionFDeriv
  exact (continuousOn_const (c := (velocitySynthesisNormalization d : ℂ))).smul hint

end

end Limit

end LandauDamping
