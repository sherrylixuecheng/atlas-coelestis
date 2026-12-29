import Coelestis.AMOPhysics.WeisskopfWignerFiniteBathAssembly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# AM-07 · Finite-bath discretization of a continuum spectral measure

Let μ be a finite positive Borel measure on the real detuning axis,
with total mass B. A finite measurable partition assigns every detuning
to a representative. The corresponding finite Hamiltonian uses the
square root of each cell mass as its coupling. An almost-everywhere
detuning mesh error bounds the difference between the exact finite
kernel and the Fourier kernel of μ.

On the forward interval [0,T] with B T² < 1, the integrated Volterra
map is a contraction in the supremum norm. This constructs the
normalized continuum amplitude. The finite matrix-exponential
amplitude is the fixed point for its actual finite kernel. A residual
estimate gives uniform convergence as the mesh error tends to zero.
No global-time convergence or Markov approximation is asserted.
Catalogue id: AM-07.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology NNReal

namespace Coelestis.AMOPhysics

/-- The continuum memory kernel of the finite positive detuning measure. -/
noncomputable def weisskopfWignerSpectralKernel (μ : Measure ℝ) (u : ℝ) : ℂ :=
  ∫ ω, Complex.exp (-(I * (ω : ℂ) * (u : ℂ))) ∂μ

/-- Each finite coupling is the nonnegative square root of its spectral cell mass. -/
noncomputable def weisskopfWignerSpectralCellCoupling {ι : Type*}
    (μ : Measure ℝ) (cell : ℝ → ι) (j : ι) : ℂ :=
  (Real.sqrt (μ.real (cell ⁻¹' {j})) : ℂ)

private lemma spectral_phase_norm (ω u : ℝ) :
    ‖Complex.exp (-(I * (ω : ℂ) * (u : ℂ)))‖ = 1 := by
  rw [show -(I * (ω : ℂ) * (u : ℂ)) = ((-ω * u : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma spectral_phase_lipschitz (x y u : ℝ) :
    ‖Complex.exp (-(I * (x : ℂ) * (u : ℂ))) -
      Complex.exp (-(I * (y : ℂ) * (u : ℂ)))‖ ≤ |y - x| * |u| := by
  have hPhase : Complex.exp (-(I * (x : ℂ) * (u : ℂ))) -
      Complex.exp (-(I * (y : ℂ) * (u : ℂ))) =
      Complex.exp (-(I * (y : ℂ) * (u : ℂ))) *
        (Complex.exp (I * (((y - x) * u : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have hArg : -(I * (y : ℂ) * (u : ℂ)) + I * (((y - x) * u : ℝ) : ℂ) =
        -(I * (x : ℂ) * (u : ℂ)) := by push_cast; ring
    rw [hArg]
  rw [hPhase, norm_mul, spectral_phase_norm, one_mul, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma spectral_kernel_norm (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    ‖weisskopfWignerSpectralKernel μ u‖ ≤ μ.real univ := by
  unfold weisskopfWignerSpectralKernel
  have h := norm_integral_le_of_norm_le (μ := μ) (integrable_const (1 : ℝ))
    (.of_forall fun ω => (spectral_phase_norm ω u).le)
  simpa using h

private lemma spectral_kernel_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (weisskopfWignerSpectralKernel μ) := by
  unfold weisskopfWignerSpectralKernel
  refine continuous_iff_continuousAt.2 fun u => ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
  · refine .of_forall fun v => ?_
    have hPhase : Continuous (fun ω : ℝ => Complex.exp (-(I * (ω : ℂ) * (v : ℂ)))) := by fun_prop
    exact hPhase.aestronglyMeasurable
  · exact .of_forall fun v => .of_forall fun ω => (spectral_phase_norm ω v).le
  · exact integrable_const _
  · exact .of_forall fun ω => (show Continuous (fun v : ℝ =>
      Complex.exp (-(I * (ω : ℂ) * (v : ℂ)))) by fun_prop).continuousAt

private lemma spectral_kernel_quantization {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (μ : Measure ℝ) [IsFiniteMeasure μ]
    (cell : ℝ → ι) (Δ : ι → ℝ) (u : ℝ) (hCell : Measurable cell) :
    weisskopfWignerFiniteBathKernel Δ (weisskopfWignerSpectralCellCoupling μ cell) u =
      ∫ ω, Complex.exp (-(I * (Δ (cell ω) : ℂ) * (u : ℂ))) ∂μ := by
  classical
  let E (j : ι) := Complex.exp (-(I * (Δ j : ℂ) * (u : ℂ)))
  let C (j : ι) := cell ⁻¹' ({j} : Set ι)
  have hC (j : ι) : MeasurableSet (C j) := hCell (measurableSet_singleton j)
  have hIntegral (j : ι) : (∫ ω, (C j).indicator (fun _ : ℝ => E j) ω ∂μ) =
      (Complex.normSq (weisskopfWignerSpectralCellCoupling μ cell j) : ℂ) * E j := by
    rw [integral_indicator_const _ (hC j)]
    have hSquare : Complex.normSq (weisskopfWignerSpectralCellCoupling μ cell j) =
        μ.real (C j) := by
      change Complex.normSq (Real.sqrt (μ.real (C j)) : ℂ) = _
      rw [Complex.normSq_ofReal, Real.mul_self_sqrt measureReal_nonneg]
    rw [hSquare]
    rfl
  calc
    _ = ∑ j, ∫ ω, (C j).indicator (fun _ : ℝ => E j) ω ∂μ := by
      unfold weisskopfWignerFiniteBathKernel
      exact Finset.sum_congr rfl fun j _ => (hIntegral j).symm
    _ = ∫ ω, ∑ j, (C j).indicator (fun _ : ℝ => E j) ω ∂μ := by
      rw [integral_finsetSum Finset.univ (fun j _ => (integrable_const (E j)).indicator (hC j))]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      change (∑ j, (C j).indicator (fun _ : ℝ => E j) ω) = E (cell ω)
      rw [Finset.sum_eq_single (cell ω)]
      · simp [C, E]
      · intro j _ hj
        simp [C, hj.symm]
      · simp

/-- Assigning spectral mass to finite detuning representatives gives
the kernel error bounded by total mass times detuning mesh times delay. -/
theorem weisskopfWigner_spectral_discrete_kernel_bound {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (cell : ℝ → ι) (Δ : ι → ℝ) (η u : ℝ)
    (hCell : Measurable cell) (hη : 0 ≤ η)
    (hMesh : ∀ᵐ ω ∂μ, |ω - Δ (cell ω)| ≤ η) :
    ‖weisskopfWignerFiniteBathKernel Δ (weisskopfWignerSpectralCellCoupling μ cell) u -
      weisskopfWignerSpectralKernel μ u‖ ≤ μ.real univ * η * |u| ∧
    ‖weisskopfWignerFiniteBathKernel Δ (weisskopfWignerSpectralCellCoupling μ cell) u‖ ≤ μ.real univ := by
  rw [spectral_kernel_quantization μ cell Δ u hCell]
  let f (ω : ℝ) := Complex.exp (-(I * (Δ (cell ω) : ℂ) * (u : ℂ)))
  let F (ω : ℝ) := Complex.exp (-(I * (ω : ℂ) * (u : ℂ)))
  have hPhase : Continuous (fun x : ℝ => Complex.exp (-(I * (x : ℂ) * (u : ℂ)))) := by fun_prop
  have hfMeas : Measurable f := hPhase.measurable.comp ((measurable_of_countable Δ).comp hCell)
  have hFMeas : Measurable F := (show Continuous F by dsimp [F]; fun_prop).measurable
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).mono' hfMeas.aestronglyMeasurable
    (.of_forall fun ω => (spectral_phase_norm (Δ (cell ω)) u).le)
  have hF : Integrable F μ := (integrable_const (1 : ℝ)).mono' hFMeas.aestronglyMeasurable
    (.of_forall fun ω => (spectral_phase_norm ω u).le)
  constructor
  · change ‖(∫ ω, f ω ∂μ) - (∫ ω, F ω ∂μ)‖ ≤ _
    rw [← integral_sub hf hF]
    have hBound : ∀ᵐ ω ∂μ, ‖f ω - F ω‖ ≤ η * |u| :=
      hMesh.mono fun ω hω => (spectral_phase_lipschitz (Δ (cell ω)) ω u).trans
        (mul_le_mul_of_nonneg_right hω (abs_nonneg u))
    calc
      _ ≤ ∫ _ : ℝ, η * |u| ∂μ := norm_integral_le_of_norm_le (integrable_const _) hBound
      _ = _ := by simp only [integral_const, smul_eq_mul]; ring
  · have h := norm_integral_le_of_norm_le (μ := μ) (integrable_const (1 : ℝ))
      (.of_forall fun ω => (spectral_phase_norm (Δ (cell ω)) u).le)
    simpa only [integral_const, smul_eq_mul, mul_one] using h

private noncomputable def spectralConvolution (K c : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, K (t - s) * c s

private lemma spectralConvolution_continuous {K c : ℝ → ℂ}
    (hK : Continuous K) (hc : Continuous c) : Continuous (spectralConvolution K c) := by
  unfold spectralConvolution
  have hJoint : Continuous (Function.uncurry fun (t s : ℝ) => K (t - s) * c s) :=
    (hK.comp (continuous_fst.sub continuous_snd)).mul (hc.comp continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hJoint continuous_id

private noncomputable def spectralStep (K c : ℝ → ℂ) (t : ℝ) : ℂ :=
  1 - ∫ r in (0 : ℝ)..t, spectralConvolution K c r

private lemma spectralStep_hasDerivAt {K c : ℝ → ℂ}
    (hK : Continuous K) (hc : Continuous c) (t : ℝ) :
    HasDerivAt (spectralStep K c) (-spectralConvolution K c t) t := by
  unfold spectralStep
  exact (((spectralConvolution_continuous hK hc).integral_hasStrictDerivAt 0 t).hasDerivAt).const_sub 1

private lemma spectralStep_continuous {K c : ℝ → ℂ} (hK : Continuous K) (hc : Continuous c) :
    Continuous (spectralStep K c) :=
  continuous_iff_continuousAt.2 fun t => (spectralStep_hasDerivAt hK hc t).continuousAt

private lemma spectralConvolution_congr (K : ℝ → ℂ) {c d : ℝ → ℂ} {T : ℝ}
    (h : EqOn c d (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    spectralConvolution K c t = spectralConvolution K d t := by
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht.1] using hs
  exact congrArg (K (t - s) * ·) (h ⟨hs'.1, hs'.2.trans ht.2⟩)

private lemma spectralStep_congr (K : ℝ → ℂ) {c d : ℝ → ℂ} {T : ℝ}
    (h : EqOn c d (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    spectralStep K c t = spectralStep K d t := by
  unfold spectralStep
  apply congrArg (fun x : ℂ => 1 - x)
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht.1] using hr
  exact spectralConvolution_congr K h ⟨hr'.1, hr'.2.trans ht.2⟩

private lemma spectralStep_diff_le {K L c d : ℝ → ℂ} {T A t : ℝ}
    (hK : Continuous K) (hL : Continuous L) (hc : Continuous c) (hd : Continuous d)
    (hA : 0 ≤ A) (ht : t ∈ Icc (0 : ℝ) T)
    (h : ∀ r ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) r,
      ‖K (r - s) * c s - L (r - s) * d s‖ ≤ A) :
    ‖spectralStep K c t - spectralStep L d t‖ ≤ A * T ^ 2 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hInner (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
      ‖spectralConvolution K c r - spectralConvolution L d r‖ ≤ A * T := by
    unfold spectralConvolution
    have h₁ : IntervalIntegrable (fun s => K (r - s) * c s) volume 0 r :=
      ((hK.comp (continuous_const.sub continuous_id)).mul hc).intervalIntegrable 0 r
    have h₂ : IntervalIntegrable (fun s => L (r - s) * d s) volume 0 r :=
      ((hL.comp (continuous_const.sub continuous_id)).mul hd).intervalIntegrable 0 r
    rw [← intervalIntegral.integral_sub h₁ h₂]
    calc
      _ ≤ A * |r - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        have hs' : s ∈ Ioc (0 : ℝ) r := by simpa [uIoc_of_le hr.1] using hs
        exact h r hr s ⟨hs'.1.le, hs'.2⟩
      _ ≤ _ := by rw [sub_zero, abs_of_nonneg hr.1]; exact mul_le_mul_of_nonneg_left hr.2 hA
  have h₁ := (spectralConvolution_continuous hK hc).intervalIntegrable (μ := volume) 0 t
  have h₂ := (spectralConvolution_continuous hL hd).intervalIntegrable (μ := volume) 0 t
  have hDiff : spectralStep K c t - spectralStep L d t =
      -(∫ r in (0 : ℝ)..t, spectralConvolution K c r - spectralConvolution L d r) := by
    unfold spectralStep
    rw [intervalIntegral.integral_sub h₁ h₂]
    ring
  rw [hDiff, norm_neg]
  calc
    _ ≤ (A * T) * |t - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hr' : r ∈ Ioc (0 : ℝ) t := by simpa [uIoc_of_le ht.1] using hr
      exact hInner r ⟨hr'.1.le, hr'.2.trans ht.2⟩
    _ ≤ A * T ^ 2 := by
      rw [sub_zero, abs_of_nonneg ht.1, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hA hT)

private def spectralWindowPoint (T : ℝ) (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma spectralWindowPoint_eq (T : ℝ) (hT : 0 ≤ T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) : (spectralWindowPoint T hT t : ℝ) = t := by
  change max 0 (min t T) = t
  rw [min_eq_left ht.2, max_eq_right ht.1]

private noncomputable def spectralWindowExtension (T : ℝ) (hT : 0 ≤ T)
    (c : C(Icc (0 : ℝ) T, ℂ)) (t : ℝ) : ℂ := c (spectralWindowPoint T hT t)

private lemma spectralWindowExtension_continuous (T : ℝ) (hT : 0 ≤ T)
    (c : C(Icc (0 : ℝ) T, ℂ)) : Continuous (spectralWindowExtension T hT c) := by
  exact c.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)

private lemma spectralWindowExtension_eq (T : ℝ) (hT : 0 ≤ T) (c : C(Icc (0 : ℝ) T, ℂ))
    (t : Icc (0 : ℝ) T) : spectralWindowExtension T hT c t = c t := by
  unfold spectralWindowExtension
  exact congrArg c (Subtype.ext (spectralWindowPoint_eq T hT t.property))

private noncomputable def spectralWindowMap (K : ℝ → ℂ) (hK : Continuous K)
    (T : ℝ) (hT : 0 ≤ T) (c : C(Icc (0 : ℝ) T, ℂ)) : C(Icc (0 : ℝ) T, ℂ) :=
  ⟨fun t => spectralStep K (spectralWindowExtension T hT c) t,
    (spectralStep_continuous hK (spectralWindowExtension_continuous T hT c)).comp continuous_subtypeVal⟩

private lemma spectralWindow_contracting (K : ℝ → ℂ) (hK : Continuous K) (B T : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hKernel : ∀ u, ‖K u‖ ≤ B) (hShort : B * T ^ 2 < 1) :
    ContractingWith (⟨B * T ^ 2, by positivity⟩ : ℝ≥0) (spectralWindowMap K hK T hT) := by
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.2 ?_⟩
  · exact_mod_cast hShort
  intro c d
  rw [dist_eq_norm, dist_eq_norm]
  change ‖spectralWindowMap K hK T hT c - spectralWindowMap K hK T hT d‖ ≤
    (B * T ^ 2) * ‖c - d‖
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  change ‖spectralStep K (spectralWindowExtension T hT c) t -
    spectralStep K (spectralWindowExtension T hT d) t‖ ≤ (B * T ^ 2) * ‖c - d‖
  have hBound : ‖spectralStep K (spectralWindowExtension T hT c) t -
      spectralStep K (spectralWindowExtension T hT d) t‖ ≤ (B * ‖c - d‖) * T ^ 2 := by
    apply spectralStep_diff_le hK hK (spectralWindowExtension_continuous T hT c)
      (spectralWindowExtension_continuous T hT d) (by positivity) t.property
    intro r _ s _
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (hKernel _) ((c - d).norm_coe_le_norm (spectralWindowPoint T hT s))
      (norm_nonneg _) hB
  calc
    _ ≤ (B * ‖c - d‖) * T ^ 2 := hBound
    _ = _ := by ring

private lemma spectralWindow_fixed_of_derivative (K : ℝ → ℂ) (hK : Continuous K)
    (T : ℝ) (hT : 0 ≤ T) (c : ℝ → ℂ) (hc : Continuous c) (hc0 : c 0 = 1)
    (hc' : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt c (-spectralConvolution K c t) t) :
    Function.IsFixedPt (spectralWindowMap K hK T hT)
      (⟨fun t : Icc (0 : ℝ) T => c t, hc.comp continuous_subtypeVal⟩ : C(Icc (0 : ℝ) T, ℂ)) := by
  let x : C(Icc (0 : ℝ) T, ℂ) := ⟨fun t => c t, hc.comp continuous_subtypeVal⟩
  have hExtension : EqOn (spectralWindowExtension T hT x) c (Icc 0 T) := by
    intro r hr
    exact spectralWindowExtension_eq T hT x ⟨r, hr⟩
  change spectralWindowMap K hK T hT x = x
  ext t
  change spectralStep K (spectralWindowExtension T hT x) t = c t
  rw [spectralStep_congr K hExtension t.property]
  have hConv : Continuous (spectralConvolution K c) := spectralConvolution_continuous hK hc
  have hIntegration := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hc' r (by
      have hr' : r ∈ Icc (0 : ℝ) (t : ℝ) := by simpa [uIcc_of_le t.property.1] using hr
      exact ⟨hr'.1, hr'.2.trans t.property.2⟩))
    (hConv.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, hc0] at hIntegration
  unfold spectralStep
  linear_combination hIntegration

/-- On the stated short forward interval the normalized continuum
Volterra amplitude exists and is unique there, and actual finite
Hamiltonian amplitudes approach it with the explicit mesh bound. -/
theorem weisskopfWigner_spectral_continuum_discretization
    (μ : Measure ℝ) [IsFiniteMeasure μ] (T : ℝ) (hT : 0 ≤ T)
    (hShort : μ.real univ * T ^ 2 < 1) :
    ∃ c : ℝ → ℂ, Continuous c ∧ c 0 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt c
        (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c s)) t) ∧
      (∀ c' : ℝ → ℂ, Continuous c' → c' 0 = 1 →
        (∀ t ∈ Icc (0 : ℝ) T, HasDerivAt c'
          (-(∫ s in (0 : ℝ)..t, weisskopfWignerSpectralKernel μ (t - s) * c' s)) t) →
        EqOn c' c (Icc 0 T)) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
        (cell : ℝ → ι) (Δ : ι → ℝ) (η : ℝ),
        Measurable cell → 0 ≤ η → (∀ᵐ ω ∂μ, |ω - Δ (cell ω)| ≤ η) →
        ∀ t ∈ Icc (0 : ℝ) T,
          ‖weisskopfWignerFiniteBathState Δ (weisskopfWignerSpectralCellCoupling μ cell) t none - c t‖ ≤
            μ.real univ * η * T ^ 3 / (1 - μ.real univ * T ^ 2) ^ 2) := by
  let K := weisskopfWignerSpectralKernel μ
  let B := μ.real univ
  let q := B * T ^ 2
  have hB : 0 ≤ B := measureReal_nonneg
  have hK : Continuous K := spectral_kernel_continuous μ
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hDen : 0 < 1 - q := sub_pos.mpr hShort
  let P := spectralWindowMap K hK T hT
  have hP : ContractingWith (⟨q, hq⟩ : ℝ≥0) P :=
    spectralWindow_contracting K hK B T hB hT (spectral_kernel_norm μ) hShort
  let x := hP.fixedPoint P
  let ext := spectralWindowExtension T hT x
  let c := spectralStep K ext
  have hExt : Continuous ext := spectralWindowExtension_continuous T hT x
  have hx : Function.IsFixedPt P x := hP.fixedPoint_isFixedPt
  have hAgree : EqOn ext c (Icc 0 T) := by
    intro t ht
    have hAt := congrArg (fun z : C(Icc (0 : ℝ) T, ℂ) => z ⟨t, ht⟩) hx.eq
    change c t = x ⟨t, ht⟩ at hAt
    exact (spectralWindowExtension_eq T hT x ⟨t, ht⟩).trans hAt.symm
  have hc : Continuous c := spectralStep_continuous hK hExt
  have hc0 : c 0 = 1 := by simp [c, spectralStep]
  refine ⟨c, hc, hc0, ?_, ?_, ?_⟩
  · intro t ht
    change HasDerivAt c (-spectralConvolution K c t) t
    refine (spectralStep_hasDerivAt hK hExt t).congr_deriv ?_
    rw [spectralConvolution_congr K hAgree ht]
  · intro c' hc' hc'0 hc'Deriv
    let y : C(Icc (0 : ℝ) T, ℂ) := ⟨fun t => c' t, hc'.comp continuous_subtypeVal⟩
    have hy : Function.IsFixedPt P y := spectralWindow_fixed_of_derivative K hK T hT
      c' hc' hc'0 hc'Deriv
    have hUnique : y = x := hP.fixedPoint_unique hy
    intro t ht
    have hAt := congrArg (fun z : C(Icc (0 : ℝ) T, ℂ) => z ⟨t, ht⟩) hUnique
    change c' t = x ⟨t, ht⟩ at hAt
    exact hAt.trans ((spectralWindowExtension_eq T hT x ⟨t, ht⟩).symm.trans (hAgree ht))
  · intro ι _ _ _ _ cell Δ η hCell hη hMesh t ht
    let g := weisskopfWignerSpectralCellCoupling μ cell
    let L := weisskopfWignerFiniteBathKernel Δ g
    let b (u : ℝ) := weisskopfWignerFiniteBathState Δ g u none
    have hApprox (u : ℝ) : ‖L u - K u‖ ≤ B * η * |u| ∧ ‖L u‖ ≤ B :=
      weisskopfWigner_spectral_discrete_kernel_bound μ cell Δ η u hCell hη hMesh
    have hL : Continuous L := by
      unfold L weisskopfWignerFiniteBathKernel
      exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (by fun_prop)
    have hb (u : ℝ) : HasDerivAt b (-spectralConvolution L b u) u :=
      weisskopfWigner_finite_bath_retarded_kernel Δ g u
    have hbC : Continuous b := continuous_iff_continuousAt.2 fun u => (hb u).continuousAt
    have hb0 : b 0 = 1 := (weisskopfWigner_finite_bath_initial_curvature Δ g).1
    let y : C(Icc (0 : ℝ) T, ℂ) := ⟨fun u => b u, hbC.comp continuous_subtypeVal⟩
    let Q := spectralWindowMap L hL T hT
    have hQ : ContractingWith (⟨q, hq⟩ : ℝ≥0) Q :=
      spectralWindow_contracting L hL B T hB hT (fun u => (hApprox u).2) hShort
    have hy : Function.IsFixedPt Q y :=
      spectralWindow_fixed_of_derivative L hL T hT b hbC hb0 (fun u _ => hb u)
    have hZero : ‖Q 0‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ (by norm_num)).2 fun u => ?_
      change ‖spectralStep L (spectralWindowExtension T hT 0) u‖ ≤ 1
      simp [spectralStep, spectralConvolution, spectralWindowExtension]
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
    have hResidual : dist y (P y) ≤ B * η * T ^ 3 * ‖y‖ := by
      rw [show dist y (P y) = dist (Q y) (P y) from congrArg (fun z => dist z (P y)) hy.eq.symm,
        dist_eq_norm]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
      let d := spectralWindowExtension T hT y
      have hd : Continuous d := spectralWindowExtension_continuous T hT y
      change ‖spectralStep L d u - spectralStep K d u‖ ≤ _
      have hStep : ‖spectralStep L d u - spectralStep K d u‖ ≤ (B * η * T * ‖y‖) * T ^ 2 := by
        apply spectralStep_diff_le hL hK hd hd (by positivity) u.property
        intro r hr s hs
        rw [← sub_mul, norm_mul]
        have hDelay : |r - s| ≤ T := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
          linarith [hr.2, hs.1]
        have hKernel := (hApprox (r - s)).1.trans (mul_le_mul_of_nonneg_left hDelay (by positivity))
        exact mul_le_mul hKernel (y.norm_coe_le_norm (spectralWindowPoint T hT s))
          (norm_nonneg _) (by positivity)
      calc
        _ ≤ _ := hStep
        _ = _ := by ring
    have hCompare : dist y x ≤ B * η * T ^ 3 / (1 - q) ^ 2 := by
      calc
        _ ≤ dist y (P y) / (1 - q) := hP.dist_fixedPoint_le y
        _ ≤ (B * η * T ^ 3 * ‖y‖) / (1 - q) := div_le_div_of_nonneg_right hResidual hDen.le
        _ ≤ (B * η * T ^ 3 * (1 / (1 - q))) / (1 - q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYnorm (by positivity)) hDen.le
        _ = _ := by field_simp [hDen.ne']
    have hAt := (y - x).norm_coe_le_norm ⟨t, ht⟩
    have hValue : x ⟨t, ht⟩ = c t :=
      (spectralWindowExtension_eq T hT x ⟨t, ht⟩).symm.trans (hAgree ht)
    rw [dist_eq_norm] at hCompare
    change ‖b t - x ⟨t, ht⟩‖ ≤ ‖y - x‖ at hAt
    rw [hValue] at hAt
    exact hAt.trans hCompare

end Coelestis.AMOPhysics
