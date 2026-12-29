import Coelestis.AMOPhysics.WeisskopfWignerSpectralDiscretizationAssembly
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# AM-07 · Global continuum spectral amplitude and finite-bath convergence

A finite positive measure on detuning space defines the exact
continuum memory kernel. The normalized Volterra amplitude extends
to all nonnegative times and is unique there. If the spectral
mass is B, conjugate the integrated Volterra map by the weight
`exp(−λ t)` with `λ=1+B`. Its contraction constant is
`q=B/λ²<1` on every finite forward interval. The normalized
window solutions agree on their overlaps.

For a measurable spectral partition with mesh error η, the actual
finite star-Hamiltonian amplitude satisfies the corresponding
finite-kernel Volterra equation. The weighted fixed-point residual
gives a uniform error bound
`exp(λT) (B η T/λ²)/(1−q)²` on every finite forward horizon.
The derivative at zero is zero. No infinite-time decay or Markov
linewidth is asserted.
Catalogue id: AM-07.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology NNReal

namespace Coelestis.AMOPhysics

private lemma global_spectral_phase_norm (ω u : ℝ) :
    ‖Complex.exp (-(I * (ω : ℂ) * (u : ℂ)))‖ = 1 := by
  rw [show -(I * (ω : ℂ) * (u : ℂ)) = ((-ω * u : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma global_spectral_kernel_norm (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    ‖weisskopfWignerSpectralKernel μ u‖ ≤ μ.real univ := by
  unfold weisskopfWignerSpectralKernel
  have h := norm_integral_le_of_norm_le (μ := μ) (integrable_const (1 : ℝ))
    (.of_forall fun ω => (global_spectral_phase_norm ω u).le)
  simpa using h

private lemma global_spectral_kernel_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (weisskopfWignerSpectralKernel μ) := by
  unfold weisskopfWignerSpectralKernel
  refine continuous_iff_continuousAt.2 fun u => ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
  · refine .of_forall fun v => ?_
    have hPhase : Continuous (fun ω : ℝ => Complex.exp (-(I * (ω : ℂ) * (v : ℂ)))) := by fun_prop
    exact hPhase.aestronglyMeasurable
  · exact .of_forall fun v => .of_forall fun ω => (global_spectral_phase_norm ω v).le
  · exact integrable_const _
  · exact .of_forall fun ω => (show Continuous (fun v : ℝ =>
      Complex.exp (-(I * (ω : ℂ) * (v : ℂ)))) by fun_prop).continuousAt

private noncomputable def global_spectralConvolution (K c : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, K (t - s) * c s

private lemma global_spectralConvolution_continuous {K c : ℝ → ℂ}
    (hK : Continuous K) (hc : Continuous c) : Continuous (global_spectralConvolution K c) := by
  unfold global_spectralConvolution
  have hJoint : Continuous (Function.uncurry fun (t s : ℝ) => K (t - s) * c s) :=
    (hK.comp (continuous_fst.sub continuous_snd)).mul (hc.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hJoint continuous_id

private noncomputable def global_spectralStep (K c : ℝ → ℂ) (t : ℝ) : ℂ :=
  1 - ∫ r in (0 : ℝ)..t, global_spectralConvolution K c r

private lemma global_spectralStep_hasDerivAt {K c : ℝ → ℂ}
    (hK : Continuous K) (hc : Continuous c) (t : ℝ) :
    HasDerivAt (global_spectralStep K c) (-global_spectralConvolution K c t) t := by
  unfold global_spectralStep
  exact (((global_spectralConvolution_continuous hK hc).integral_hasStrictDerivAt 0 t).hasDerivAt).const_sub 1

private lemma global_spectralStep_continuous {K c : ℝ → ℂ} (hK : Continuous K) (hc : Continuous c) :
    Continuous (global_spectralStep K c) :=
  continuous_iff_continuousAt.2 fun t => (global_spectralStep_hasDerivAt hK hc t).continuousAt

private lemma global_spectralConvolution_congr (K : ℝ → ℂ) {c d : ℝ → ℂ} {T : ℝ}
    (h : EqOn c d (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    global_spectralConvolution K c t = global_spectralConvolution K d t := by
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht.1] using hs
  exact congrArg (K (t - s) * ·) (h ⟨hs'.1, hs'.2.trans ht.2⟩)

private lemma global_spectralStep_congr (K : ℝ → ℂ) {c d : ℝ → ℂ} {T : ℝ}
    (h : EqOn c d (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    global_spectralStep K c t = global_spectralStep K d t := by
  unfold global_spectralStep
  apply congrArg (fun x : ℂ => 1 - x)
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht.1] using hr
  exact global_spectralConvolution_congr K h ⟨hr'.1, hr'.2.trans ht.2⟩

private def global_spectralWindowPoint (T : ℝ) (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma global_spectralWindowPoint_eq (T : ℝ) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : (global_spectralWindowPoint T hT t : ℝ) = t := by
  change max 0 (min t T) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

private noncomputable def global_spectralWindowExtension (T : ℝ) (hT : 0 ≤ T)
    (c : C(Icc (0 : ℝ) T, ℂ)) (t : ℝ) : ℂ := c (global_spectralWindowPoint T hT t)

private lemma global_spectralWindowExtension_continuous (T : ℝ) (hT : 0 ≤ T)
    (c : C(Icc (0 : ℝ) T, ℂ)) : Continuous (global_spectralWindowExtension T hT c) := by
  exact c.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)

private lemma global_spectralWindowExtension_eq (T : ℝ) (hT : 0 ≤ T) (c : C(Icc (0 : ℝ) T, ℂ))
    (t : Icc (0 : ℝ) T) : global_spectralWindowExtension T hT c t = c t := by
  unfold global_spectralWindowExtension
  exact congrArg c (Subtype.ext (global_spectralWindowPoint_eq T hT t.property))

private lemma global_exp_integral_le {lam t : ℝ} (hLam : 0 < lam) :
    (∫ s in (0 : ℝ)..t, Real.exp (lam * s)) ≤ Real.exp (lam * t) / lam := by
  have hExp : Continuous (fun s : ℝ => Real.exp (lam * s)) := by fun_prop
  have hDeriv (s : ℝ) : HasDerivAt (fun r : ℝ => Real.exp (lam * r) / lam)
      (Real.exp (lam * s)) s := by
    refine ((((hasDerivAt_id' s).const_mul lam).exp).div_const lam).congr_deriv ?_
    simp [hLam.ne']
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s)
    (hExp.intervalIntegrable 0 t)
  rw [hIntegral, mul_zero, Real.exp_zero]
  exact sub_le_self _ (div_nonneg zero_le_one hLam.le)

private lemma global_weighted_integral_le {f : ℝ → ℂ} {lam t C : ℝ} (hLam : 0 < lam)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (h : ∀ s ∈ Icc (0 : ℝ) t, ‖f s‖ ≤ C * Real.exp (lam * s)) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ C / lam * Real.exp (lam * t) := by
  have hExp : Continuous (fun s : ℝ => C * Real.exp (lam * s)) := by fun_prop
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, C * Real.exp (lam * s) :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (.of_forall fun s hs => h s ⟨hs.1.le, hs.2⟩) (hExp.intervalIntegrable 0 t)
    _ ≤ C * (Real.exp (lam * t) / lam) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (global_exp_integral_le hLam) hC
    _ = _ := by ring

private lemma global_weighted_step_le {K L c d : ℝ → ℂ} {T lam A t : ℝ}
    (hK : Continuous K) (hL : Continuous L) (hc : Continuous c) (hd : Continuous d)
    (hLam : 0 < lam) (hA : 0 ≤ A) (ht : t ∈ Icc (0 : ℝ) T)
    (h : ∀ r ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) r,
      ‖K (r - s) * c s - L (r - s) * d s‖ ≤ A * Real.exp (lam * s)) :
    Real.exp (-lam * t) * ‖global_spectralStep K c t - global_spectralStep L d t‖ ≤ A / lam ^ 2 := by
  have hInner (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      ‖global_spectralConvolution K c r - global_spectralConvolution L d r‖ ≤
        A / lam * Real.exp (lam * r) := by
    unfold global_spectralConvolution
    have h₁ : IntervalIntegrable (fun s => K (r - s) * c s) volume 0 r :=
      ((hK.comp (continuous_const.sub continuous_id)).mul hc).intervalIntegrable 0 r
    have h₂ : IntervalIntegrable (fun s => L (r - s) * d s) volume 0 r :=
      ((hL.comp (continuous_const.sub continuous_id)).mul hd).intervalIntegrable 0 r
    rw [← intervalIntegral.integral_sub h₁ h₂]
    exact global_weighted_integral_le hLam hr.1 hA (h r hr)
  have h₁ := (global_spectralConvolution_continuous hK hc).intervalIntegrable (μ := volume) 0 t
  have h₂ := (global_spectralConvolution_continuous hL hd).intervalIntegrable (μ := volume) 0 t
  have hDiff : global_spectralStep K c t - global_spectralStep L d t =
      -(∫ r in (0 : ℝ)..t, global_spectralConvolution K c r - global_spectralConvolution L d r) := by
    unfold global_spectralStep
    rw [intervalIntegral.integral_sub h₁ h₂]
    ring
  rw [hDiff, norm_neg]
  have hBound := global_weighted_integral_le hLam ht.1 (div_nonneg hA hLam.le)
    (fun r hr => hInner r ⟨hr.1, hr.2.trans ht.2⟩)
  calc
    _ ≤ Real.exp (-lam * t) * (A / lam / lam * Real.exp (lam * t)) :=
      mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _)
    _ = A / lam ^ 2 := by
      have hCancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      rw [show Real.exp (-lam * t) * (A / lam / lam * Real.exp (lam * t)) =
        (A / lam ^ 2) * (Real.exp (-lam * t) * Real.exp (lam * t)) by ring, hCancel, mul_one]

private noncomputable def global_unweight (lam T : ℝ) (hT : 0 ≤ T)
    (c : C(Icc (0 : ℝ) T, ℂ)) (t : ℝ) : ℂ :=
  (Real.exp (lam * t) : ℂ) * global_spectralWindowExtension T hT c t

private lemma global_unweight_continuous (lam T : ℝ) (hT : 0 ≤ T)
    (c : C(Icc (0 : ℝ) T, ℂ)) : Continuous (global_unweight lam T hT c) := by
  unfold global_unweight
  have hExp : Continuous (fun t : ℝ => (Real.exp (lam * t) : ℂ)) := by fun_prop
  exact hExp.mul (global_spectralWindowExtension_continuous T hT c)

private noncomputable def global_weightedMap (K : ℝ → ℂ) (hK : Continuous K)
    (lam T : ℝ) (hT : 0 ≤ T) (c : C(Icc (0 : ℝ) T, ℂ)) : C(Icc (0 : ℝ) T, ℂ) :=
  ⟨fun t => (Real.exp (-lam * t) : ℂ) * global_spectralStep K (global_unweight lam T hT c) t,
   ((show Continuous (fun t : ℝ => (Real.exp (-lam * t) : ℂ)) by fun_prop).mul
     (global_spectralStep_continuous hK (global_unweight_continuous lam T hT c))).comp continuous_subtypeVal⟩

private lemma global_weighted_contracting (K : ℝ → ℂ) (hK : Continuous K)
    (B lam T : ℝ) (hB : 0 ≤ B) (hLam : 0 < lam) (hT : 0 ≤ T)
    (hKernel : ∀ u, ‖K u‖ ≤ B) (hSmall : B / lam ^ 2 < 1) :
    ContractingWith (⟨B / lam ^ 2, by positivity⟩ : ℝ≥0) (global_weightedMap K hK lam T hT) := by
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.2 ?_⟩
  · exact_mod_cast hSmall
  intro c d
  rw [dist_eq_norm, dist_eq_norm]
  change ‖global_weightedMap K hK lam T hT c - global_weightedMap K hK lam T hT d‖ ≤
    (B / lam ^ 2) * ‖c - d‖
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  change ‖(Real.exp (-lam * t) : ℂ) *
      global_spectralStep K (global_unweight lam T hT c) t -
    (Real.exp (-lam * t) : ℂ) * global_spectralStep K (global_unweight lam T hT d) t‖ ≤ _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hBound : Real.exp (-lam * t) *
      ‖global_spectralStep K (global_unweight lam T hT c) t -
        global_spectralStep K (global_unweight lam T hT d) t‖ ≤ (B * ‖c - d‖) / lam ^ 2 := by
    apply global_weighted_step_le hK hK (global_unweight_continuous lam T hT c)
      (global_unweight_continuous lam T hT d) hLam (by positivity) t.property
    intro r _ s _
    rw [← mul_sub]
    have hFactors : global_unweight lam T hT c s - global_unweight lam T hT d s =
        (Real.exp (lam * s) : ℂ) * (c - d) (global_spectralWindowPoint T hT s) := by
      simp [global_unweight, global_spectralWindowExtension, mul_sub]
    rw [hFactors, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ B * (Real.exp (lam * s) * ‖c - d‖) :=
        mul_le_mul (hKernel _) (mul_le_mul_of_nonneg_left ((c - d).norm_coe_le_norm _)
          (Real.exp_nonneg _)) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hB
      _ = _ := by ring
  exact hBound.trans_eq (by ring)

private lemma global_weight_inv (lam t : ℝ) :
    (Real.exp (lam * t) : ℂ) * (Real.exp (-lam * t) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]

private noncomputable def global_weightedRestriction (lam T : ℝ) (c : ℝ → ℂ)
    (hc : Continuous c) : C(Icc (0 : ℝ) T, ℂ) :=
  ⟨fun t => (Real.exp (-lam * t) : ℂ) * c t,
    ((show Continuous (fun t : ℝ => (Real.exp (-lam * t) : ℂ)) by fun_prop).mul hc).comp
      continuous_subtypeVal⟩

private lemma global_weighted_fixed_of_derivative (K : ℝ → ℂ) (hK : Continuous K)
    (lam T : ℝ) (hT : 0 ≤ T) (c : ℝ → ℂ) (hc : Continuous c) (hc0 : c 0 = 1)
    (hc' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt c (-global_spectralConvolution K c t) (Ici 0) t) :
    Function.IsFixedPt (global_weightedMap K hK lam T hT)
      (global_weightedRestriction lam T c hc) := by
  let w := global_weightedRestriction lam T c hc
  have hExtension : EqOn (global_unweight lam T hT w) c (Icc 0 T) := by
    intro r hr
    unfold global_unweight
    rw [global_spectralWindowExtension_eq T hT w ⟨r, hr⟩]
    change (Real.exp (lam * r) : ℂ) * ((Real.exp (-lam * r) : ℂ) * c r) = c r
    rw [← mul_assoc, global_weight_inv, one_mul]
  change global_weightedMap K hK lam T hT w = w
  ext t
  change (Real.exp (-lam * t) : ℂ) *
      global_spectralStep K (global_unweight lam T hT w) t =
    (Real.exp (-lam * t) : ℂ) * c t
  apply congrArg (fun z : ℂ => (Real.exp (-lam * t) : ℂ) * z)
  rw [global_spectralStep_congr K hExtension t.property]
  have hConv : Continuous (global_spectralConvolution K c) := global_spectralConvolution_continuous hK hc
  have hIntegration := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1
    hc.continuousOn
    (fun r hr => (hc' r ⟨hr.1.le, hr.2.le.trans t.property.2⟩).mono
      (fun s hs => hr.1.le.trans hs.le))
    (hConv.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, hc0] at hIntegration
  unfold global_spectralStep
  linear_combination hIntegration

private lemma global_spectral_window (μ : Measure ℝ) [IsFiniteMeasure μ]
    (lam T : ℝ) (hLam : 0 < lam) (hT : 0 ≤ T) (hSmall : μ.real univ / lam ^ 2 < 1) :
    let B := μ.real univ
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt c (-global_spectralConvolution (weisskopfWignerSpectralKernel μ) c t) t) ∧
      (∀ c' : ℝ → ℂ, Continuous c' → c' 0 = 1 →
        (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt c'
          (-global_spectralConvolution (weisskopfWignerSpectralKernel μ) c' t) (Ici 0) t) →
        EqOn c' c (Icc 0 T)) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
        (cell : ℝ → ι) (Δ : ι → ℝ) (η : ℝ),
        Measurable cell → 0 ≤ η → (∀ᵐ ω ∂μ, |ω - Δ (cell ω)| ≤ η) →
        ∀ t ∈ Icc (0 : ℝ) T,
          ‖weisskopfWignerFiniteBathState Δ (weisskopfWignerSpectralCellCoupling μ cell) t none - c t‖ ≤
            Real.exp (lam * T) * (B * η * T / lam ^ 2) / (1 - B / lam ^ 2) ^ 2) := by
  let K := weisskopfWignerSpectralKernel μ
  let B := μ.real univ
  let q := B / lam ^ 2
  have hB : 0 ≤ B := measureReal_nonneg
  have hK : Continuous K := global_spectral_kernel_continuous μ
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hDen : 0 < 1 - q := sub_pos.mpr hSmall
  let P := global_weightedMap K hK lam T hT
  have hP : ContractingWith (⟨q, hq⟩ : ℝ≥0) P :=
    global_weighted_contracting K hK B lam T hB hLam hT (global_spectral_kernel_norm μ) hSmall
  let x := hP.fixedPoint P
  let ext := global_unweight lam T hT x
  let c := global_spectralStep K ext
  have hExt : Continuous ext := global_unweight_continuous lam T hT x
  have hx : Function.IsFixedPt P x := hP.fixedPoint_isFixedPt
  have hWeighted (t : Icc (0 : ℝ) T) : x t = (Real.exp (-lam * t) : ℂ) * c t :=
    (congrArg (fun z : C(Icc (0 : ℝ) T, ℂ) => z t) hx.eq).symm
  have hReconstructed (t : Icc (0 : ℝ) T) : c t = (Real.exp (lam * t) : ℂ) * x t := by
    conv_rhs => rw [hWeighted]
    rw [← mul_assoc, global_weight_inv, one_mul]
  have hAgree : EqOn ext c (Icc 0 T) := by
    intro t ht
    unfold ext global_unweight
    rw [global_spectralWindowExtension_eq T hT x ⟨t, ht⟩]
    exact (hReconstructed ⟨t, ht⟩).symm
  have hc : Continuous c := global_spectralStep_continuous hK hExt
  have hc0 : c 0 = 1 := by simp [c, global_spectralStep]
  refine ⟨c, hc, hc0, ?_, ?_, ?_⟩
  · intro t ht
    refine (global_spectralStep_hasDerivAt hK hExt t).congr_deriv ?_
    rw [global_spectralConvolution_congr K hAgree ht]
  · intro c' hc' hc'0 hc'Deriv
    let y := global_weightedRestriction lam T c' hc'
    have hy : Function.IsFixedPt P y := global_weighted_fixed_of_derivative K hK lam T hT
      c' hc' hc'0 hc'Deriv
    have hUnique : y = x := hP.fixedPoint_unique hy
    intro t ht
    have hAt := congrArg (fun z : C(Icc (0 : ℝ) T, ℂ) => z ⟨t, ht⟩) hUnique
    change (Real.exp (-lam * t) : ℂ) * c' t = x ⟨t, ht⟩ at hAt
    rw [hWeighted ⟨t, ht⟩] at hAt
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hAt
  · intro ι _ _ _ _ cell Δ η hCell hη hMesh t ht
    let g := weisskopfWignerSpectralCellCoupling μ cell
    let L := weisskopfWignerFiniteBathKernel Δ g
    let b (u : ℝ) := weisskopfWignerFiniteBathState Δ g u none
    have hApprox (u : ℝ) : ‖L u - K u‖ ≤ B * η * |u| ∧ ‖L u‖ ≤ B :=
      weisskopfWigner_spectral_discrete_kernel_bound μ cell Δ η u hCell hη hMesh
    have hL : Continuous L := by
      unfold L weisskopfWignerFiniteBathKernel
      exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (by fun_prop)
    have hb (u : ℝ) : HasDerivAt b (-global_spectralConvolution L b u) u :=
      weisskopfWigner_finite_bath_retarded_kernel Δ g u
    have hbC : Continuous b := continuous_iff_continuousAt.2 fun u => (hb u).continuousAt
    have hb0 : b 0 = 1 := (weisskopfWigner_finite_bath_initial_curvature Δ g).1
    let y := global_weightedRestriction lam T b hbC
    let Q := global_weightedMap L hL lam T hT
    have hQ : ContractingWith (⟨q, hq⟩ : ℝ≥0) Q :=
      global_weighted_contracting L hL B lam T hB hLam hT (fun u => (hApprox u).2) hSmall
    have hy : Function.IsFixedPt Q y :=
      global_weighted_fixed_of_derivative L hL lam T hT b hbC hb0
        (fun u _ => (hb u).hasDerivWithinAt)
    have hZero : ‖Q 0‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ (by norm_num)).2 fun u => ?_
      change ‖(Real.exp (-lam * u) : ℂ) *
        global_spectralStep L (global_unweight lam T hT 0) u‖ ≤ 1
      have hStep : global_spectralStep L (global_unweight lam T hT 0) u = 1 := by
        simp [global_spectralStep, global_spectralConvolution, global_unweight, global_spectralWindowExtension]
      rw [hStep, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hLam.le) u.property.1)
    have hYnorm : ‖y‖ ≤ 1 / (1 - q) := by
      have hContraction := hQ.dist_le_mul y 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hContraction
      have hTriangle := norm_add_le (Q y - Q 0) (Q 0)
      rw [sub_add_cancel] at hTriangle
      have hNorm : ‖y‖ ≤ q * ‖y‖ + 1 := by
        calc
          ‖y‖ = ‖Q y‖ := congrArg norm hy.eq.symm
          _ ≤ _ := hTriangle.trans (add_le_add hContraction hZero)
      apply (le_div_iff₀ hDen).2
      linarith
    have hResidual : dist y (P y) ≤ B * η * T / lam ^ 2 * ‖y‖ := by
      rw [show dist y (P y) = dist (Q y) (P y) from congrArg (fun z => dist z (P y)) hy.eq.symm,
        dist_eq_norm]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
      let d := global_unweight lam T hT y
      have hd : Continuous d := global_unweight_continuous lam T hT y
      change ‖(Real.exp (-lam * u) : ℂ) * global_spectralStep L d u -
        (Real.exp (-lam * u) : ℂ) * global_spectralStep K d u‖ ≤ _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hStep : Real.exp (-lam * u) *
          ‖global_spectralStep L d u - global_spectralStep K d u‖ ≤ (B * η * T * ‖y‖) / lam ^ 2 := by
        apply global_weighted_step_le hL hK hd hd hLam (by positivity) u.property
        intro r hr s hs
        rw [← sub_mul, norm_mul]
        have hDelay : |r - s| ≤ T := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hr.2, hs.1]
        have hKernel := (hApprox (r - s)).1.trans (mul_le_mul_of_nonneg_left hDelay (by positivity))
        have hNormD : ‖d s‖ ≤ Real.exp (lam * s) * ‖y‖ := by
          dsimp only [d, global_unweight, global_spectralWindowExtension]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_left (y.norm_coe_le_norm _) (Real.exp_nonneg _)
        calc
          _ ≤ (B * η * T) * (Real.exp (lam * s) * ‖y‖) :=
            mul_le_mul hKernel hNormD (norm_nonneg _) (by positivity)
          _ = _ := by ring
      exact hStep.trans_eq (by ring)
    have hCompare : dist y x ≤ (B * η * T / lam ^ 2) / (1 - q) ^ 2 := by
      calc
        _ ≤ dist y (P y) / (1 - q) := hP.dist_fixedPoint_le y
        _ ≤ ((B * η * T / lam ^ 2) * ‖y‖) / (1 - q) := div_le_div_of_nonneg_right hResidual hDen.le
        _ ≤ ((B * η * T / lam ^ 2) * (1 / (1 - q))) / (1 - q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYnorm (by positivity)) hDen.le
        _ = _ := by field_simp [hDen.ne']
    have hAt := (y - x).norm_coe_le_norm ⟨t, ht⟩
    have hBValue : b t = (Real.exp (lam * t) : ℂ) * y ⟨t, ht⟩ := by
      change b t = (Real.exp (lam * t) : ℂ) * ((Real.exp (-lam * t) : ℂ) * b t)
      rw [← mul_assoc, global_weight_inv, one_mul]
    change ‖b t - c t‖ ≤ _
    rw [hBValue, hReconstructed ⟨t, ht⟩, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [dist_eq_norm] at hCompare
    have hRate := hAt.trans hCompare
    calc
      _ ≤ Real.exp (lam * T) * ((B * η * T / lam ^ 2) / (1 - q) ^ 2) :=
        mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLam.le))
          hRate (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by dsimp only [q]; ring

/-- For every finite positive spectral measure, construct a normalized
continuum amplitude on the full nonnegative time axis. It is unique
there among continuous amplitudes satisfying the forward equation.
The actual finite Hamiltonian approximants converge uniformly on
each finite horizon at the stated mesh rate. -/
theorem weisskopfWigner_global_spectral_continuum_discretization
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    let B := μ.real univ
    let lam := 1 + B
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧ deriv c 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivAt c
        (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c s)) t) ∧
      (∀ c' : ℝ → ℂ, Continuous c' → c' 0 = 1 →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt c'
          (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c' s)) (Ici 0) t) →
        EqOn c' c (Ici 0)) ∧
      (∀ T : ℝ, 0 ≤ T →
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
        (cell : ℝ → ι) (Δ : ι → ℝ) (η : ℝ),
        Measurable cell → 0 ≤ η → (∀ᵐ ω ∂μ, |ω - Δ (cell ω)| ≤ η) →
        ∀ t ∈ Icc (0 : ℝ) T,
          ‖weisskopfWignerFiniteBathState Δ (weisskopfWignerSpectralCellCoupling μ cell) t none - c t‖ ≤
            Real.exp (lam * T) * (B * η * T / lam ^ 2) / (1 - B / lam ^ 2) ^ 2) := by
  let B := μ.real univ
  let lam := 1 + B
  let K := weisskopfWignerSpectralKernel μ
  have hB : 0 ≤ B := measureReal_nonneg
  have hLam : 0 < lam := by dsimp only [lam]; linarith
  have hSmall : B / lam ^ 2 < 1 := by
    apply (div_lt_iff₀ (sq_pos_of_pos hLam)).2
    dsimp only [lam]
    nlinarith [sq_nonneg B]
  let horizon (n : ℕ) : ℝ := (n : ℝ) + 1
  have hHorizon (n : ℕ) : 0 ≤ horizon n := by dsimp [horizon]; positivity
  have hWindows (n : ℕ) := global_spectral_window μ lam (horizon n) hLam (hHorizon n) hSmall
  choose w hw using hWindows
  let c (t : ℝ) : ℂ := if 0 ≤ t then w (Nat.ceil t) t else w 0 t
  have hOverlap {n m : ℕ} (hnm : n ≤ m) :
      EqOn (w m) (w n) (Icc (0 : ℝ) (horizon n)) := by
    have hTime : horizon n ≤ horizon m := by dsimp [horizon]; gcongr
    exact (hw n).2.2.2.1 (w m) (hw m).1 (hw m).2.1 (fun r hr =>
      ((hw m).2.2.1 r ⟨hr.1, hr.2.trans hTime⟩).hasDerivWithinAt)
  have hIndex (t : ℝ) : t < horizon (Nat.ceil t) :=
    (Nat.le_ceil t).trans_lt (by dsimp [horizon]; linarith)
  have hAgree (n : ℕ) : EqOn c (w n) (Icc (0 : ℝ) (horizon n)) := by
    intro t ht
    have htOwn : t ∈ Icc (0 : ℝ) (horizon (Nat.ceil t)) := ⟨ht.1, (hIndex t).le⟩
    dsimp only [c]
    rw [if_pos ht.1]
    rcases le_total (Nat.ceil t) n with h | h
    · exact (hOverlap h htOwn).symm
    · exact hOverlap h ht
  have hAt0 : c =ᶠ[𝓝 (0 : ℝ)] w 0 := by
    have hNear : Iio (horizon 0) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (by norm_num [horizon])
    filter_upwards [hNear] with s hs
    by_cases hs0 : 0 ≤ s
    · have hs' : s < horizon 0 := hs
      exact hAgree 0 ⟨hs0, hs'.le⟩
    · simp [c, hs0]
  have hc0 : c 0 = 1 := hAt0.eq_of_nhds.trans (hw 0).2.1
  have hODE (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt c (-global_spectralConvolution K c t) t := by
    by_cases hzero : t = 0
    · subst t
      have hw0 : (0 : ℝ) ∈ Icc (0 : ℝ) (horizon 0) := ⟨le_rfl, hHorizon 0⟩
      have h := ((hw 0).2.2.1 0 hw0).congr_of_eventuallyEq hAt0
      simpa only [global_spectralConvolution, intervalIntegral.integral_same, neg_zero] using h
    · have htPos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      have htWindow : t ∈ Icc (0 : ℝ) (horizon (Nat.ceil t)) := ⟨ht, (hIndex t).le⟩
      have hNearSet : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) (horizon (Nat.ceil t)) :=
        Icc_mem_nhds htPos (hIndex t)
      have hNear : c =ᶠ[𝓝 t] w (Nat.ceil t) :=
        hNearSet.mono (fun s hs => hAgree (Nat.ceil t) hs)
      have h := ((hw (Nat.ceil t)).2.2.1 t htWindow).congr_of_eventuallyEq hNear
      change HasDerivAt c (-global_spectralConvolution K (w (Nat.ceil t)) t) t at h
      rwa [global_spectralConvolution_congr K (hAgree (Nat.ceil t)).symm htWindow] at h
  have hc : Continuous c := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : 0 ≤ t
    · exact (hODE t ht).continuousAt
    · have hNear : c =ᶠ[𝓝 t] w 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge ht)] with s hs
        have hs' : s < 0 := hs
        simp [c, not_le.mpr hs']
      exact ((hw 0).1.continuousAt : ContinuousAt (w 0) t).congr_of_eventuallyEq hNear
  have hcDeriv0 : deriv c 0 = 0 := by
    simpa only [global_spectralConvolution, intervalIntegral.integral_same, neg_zero]
      using (hODE 0 le_rfl).deriv
  refine ⟨c, hc, hc0, hcDeriv0, hODE, ?_, ?_⟩
  · intro c' hc' hc'0 hc'Deriv t ht
    have htWindow : t ∈ Icc (0 : ℝ) (horizon (Nat.ceil t)) := ⟨ht, (hIndex t).le⟩
    have hUnique := (hw (Nat.ceil t)).2.2.2.1 c' hc' hc'0 (fun r hr => hc'Deriv r hr.1)
    exact (hUnique htWindow).trans (hAgree (Nat.ceil t) htWindow).symm
  · intro T hT ι _ _ _ _ cell Δ η hCell hη hMesh t ht
    obtain ⟨cT, _, _, _, hUnique, hCompare⟩ := global_spectral_window μ lam T hLam hT hSmall
    have hEq := hUnique c hc hc0 (fun r hr => (hODE r hr.1).hasDerivWithinAt)
    have h := hCompare cell Δ η hCell hη hMesh t ht
    rw [hEq ht]
    exact h

end Coelestis.AMOPhysics
