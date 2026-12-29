import Coelestis.GeneralRelativity.QuadrupoleNativeFarZoneAssembly
import Coelestis.GeneralRelativity.RetardedEinsteinTimeDerivativeKernelAssembly
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# GR-09 · Quantified time derivative of the native far-zone quadrupole metric

In flat spacetime of implemented signature `(+,-,-,-)` and light speed
one, take a smooth past-compact symmetric conserved covariant stress.
Its common compact spatial source lies within radius `R`, and the observer
has radius `r > R`. A uniform bound `B` and temporal Lipschitz constant
`L` apply to the time derivatives of the spatial covariant components.

The actual time derivative of the radius-scaled trace reversal differs
from the common-time third energy moment with coefficient `−2G` by at
most `4|G| vol(K) [B R/(r−R) + L R]` per component. The TT estimate
uses the same error times the appropriate absolute projection row sum.

The covariant time-derivative stress inherits regularity, causal support
and conservation. Observation-time differentiation of the exact kernel
identifies the corresponding exterior fields. Differentiation of the
actual compact spatial energy moment identifies the moment of the
differentiated stress with the first derivative of the original moment.
The existing native far-zone estimates then apply to the differentiated
stress. No radiation flux law is used.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime SpaceTime minkowskiMatrix TensorSpecies Tensor
  realLorentzTensor MeasureTheory Set Filter
open scoped ContDiff NNReal Topology

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "Y" => Fin 3 → ℝ
local notation "I" => Fin 1 ⊕ Fin 3
local notation "τ" => (Sum.inl (0 : Fin 1) : I)

private noncomputable def nativeTimeDerivativeStress (T : X → ℝT[3, .down, .down])
    (p : X) : ℝT[3, .down, .down] :=
  covTensorOfComp (fun i j => ∂_ τ (linearizedStressComponent T i j) p)

private lemma timeDerivative_component (T : X → ℝT[3, .down, .down]) (i j : I) :
    linearizedStressComponent (nativeTimeDerivativeStress T) i j =
      ∂_ τ (linearizedStressComponent T i j) := by
  funext p
  simp [linearizedStressComponent, nativeTimeDerivativeStress]

private lemma native_time_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (∂_ τ f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

private lemma timeDerivative_stress_support (T : X → ℝT[3, .down, .down]) :
    tsupport (nativeTimeDerivativeStress T) ⊆ tsupport T := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_contra hn
  have hComponent (i j : I) : tsupport (linearizedStressComponent T i j) ⊆ tsupport T := by
    change tsupport ((fun u : ℝT[3, .down, .down] => (Tensor.basis _).repr u ![i, j]) ∘ T) ⊆ _
    exact tsupport_comp_subset (by simp) T
  have hZero (i j : I) : ∂_ τ (linearizedStressComponent T i j) p = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hn (hComponent i j (tsupport_fderiv_apply_subset ℝ (Lorentz.Vector.basis τ) h))
  have hTensor : nativeTimeDerivativeStress T p = 0 := by
    change covTensorOfComp (fun i j => ∂_ τ (linearizedStressComponent T i j) p) = 0
    rw [show (fun i j => ∂_ τ (linearizedStressComponent T i j) p) = fun _ _ => 0 from
      funext fun i => funext (hZero i)]
    simp [covTensorOfComp]
  exact hp hTensor

private lemma timeDerivative_stress_regular (T : X → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j p, linearizedStressComponent T i j p = linearizedStressComponent T j i p)
    (hConserved : ∀ j p, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) p = 0)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0) :
    (∀ i j, ContDiff ℝ ∞ (linearizedStressComponent (nativeTimeDerivativeStress T) i j)) ∧
    (∀ i j p, linearizedStressComponent (nativeTimeDerivativeStress T) i j p =
      linearizedStressComponent (nativeTimeDerivativeStress T) j i p) ∧
    (∀ j p, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent (nativeTimeDerivativeStress T) i j) p = 0) ∧
    (causalRelation 3).IsPastCompact (tsupport (nativeTimeDerivativeStress T)) ∧
    (∀ s y, y ∉ K → nativeTimeDerivativeStress T ((coordinates 3).symm (s, y)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [timeDerivative_component]
    exact native_time_smooth (hSmooth i j)
  · intro i j p
    rw [timeDerivative_component, timeDerivative_component,
      show linearizedStressComponent T i j = linearizedStressComponent T j i from funext (hSymm i j)]
  · intro j p
    let f := linearizedStressComponent T
    let g (i : I) := ∂_ i (f i j)
    have hg (i : I) : Differentiable ℝ (g i) :=
      ((contDiff_infty_iff_fderiv.1 (hSmooth i j)).2.clm_apply
        (g := fun _ => Lorentz.Vector.basis i) contDiff_const).differentiable (by simp)
    have hSwap (i : I) : ∂_ i (∂_ τ (f i j)) p = ∂_ τ (g i) p := by
      have h₂ : ContDiff ℝ 2 (f i j) := (hSmooth i j).of_le (by simp)
      exact SpaceTime.deriv_comm_at i τ h₂.contDiffAt
    have hSum : ∂_ τ (fun q => ∑ i, (η i i : ℝ) * g i q) p =
        ∑ i, (η i i : ℝ) * ∂_ τ (g i) p := by
      rw [SpaceTime.deriv_eq, fderiv_fun_sum (fun i _ => (hg i p).const_mul _)]
      simp only [_root_.sum_apply, fderiv_const_mul (hg _ p), smul_apply, smul_eq_mul, SpaceTime.deriv_eq]
    have hZero : (fun q => ∑ i, (η i i : ℝ) * g i q) = fun _ => 0 := funext (hConserved j)
    calc
      _ = ∑ i, (η i i : ℝ) * ∂_ τ (g i) p := by
        apply Finset.sum_congr rfl
        intro i _
        rw [timeDerivative_component T i j]
        change (η i i : ℝ) * ∂_ i (∂_ τ (f i j)) p = (η i i : ℝ) * ∂_ τ (g i) p
        rw [hSwap i]
      _ = ∂_ τ (fun q => ∑ i, (η i i : ℝ) * g i q) p := hSum.symm
      _ = 0 := by rw [hZero, SpaceTime.deriv_const_at]
  · exact CausalRelation.IsPastCompact.mono _ hPast (isClosed_tsupport _)
      (timeDerivative_stress_support T)
  · intro s y hy
    have hSpace : tsupport T ⊆ (fun q : X => (coordinates 3 q).2) ⁻¹' K := by
      apply closure_minimal _ (hK.isClosed.preimage (continuous_snd.comp (coordinates 3).continuous))
      intro q hq
      by_contra hqK
      exact hq (by
        have hOff := hSource (coordinates 3 q).1 (coordinates 3 q).2 hqK
        change T ((coordinates 3).symm (coordinates 3 q)) = 0 at hOff
        rwa [ContinuousLinearEquiv.symm_apply_apply] at hOff)
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hMem := hSpace (timeDerivative_stress_support T h)
    change (coordinates 3 ((coordinates 3).symm (s, y))).2 ∈ K at hMem
    rw [ContinuousLinearEquiv.apply_symm_apply] at hMem
    exact hy hMem

private lemma native_time_line {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (y : Space 3) :
    HasDerivAt (fun s => f ((coordinates 3).symm (s, y)))
      (∂_ τ f ((coordinates 3).symm (t, y))) t := by
  let e := (coordinates 3).symm
  let p := e (t, y)
  have hLine : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hp := e.hasFDerivAt.comp_hasDerivAt t hLine
  have h := (hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt t hp
  have hTime : e (1, 0) = Lorentz.Vector.basis τ := by
    change (coordinates 3).symm (1, 0) = _
    rw [← coordinates_basis_time, ContinuousLinearEquiv.symm_apply_apply]
  change HasDerivAt (f ∘ (e ∘ fun s : ℝ => (s, y)))
    (fderiv ℝ f p (Lorentz.Vector.basis τ)) t
  rw [← hTime]
  exact h

private lemma compact_moment_parameter_hasDerivAt
    (F F' : ℝ → Y → ℝ) (K : Set Y) (hK : IsCompact K) (t : ℝ)
    (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hOff : ∀ s y, y ∉ K → F s y = 0)
    (hOff' : ∀ s y, y ∉ K → F' s y = 0)
    (hD : ∀ s y, HasDerivAt (fun v => F v y) (F' s y) s) :
    HasDerivAt (fun s => ∫ y, F s y) (∫ y, F' t y) t := by
  have hMeas (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (hF.comp (Continuous.prodMk_right s)).aestronglyMeasurable
  have hInt : Integrable (F t) :=
    (hF.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun y hy => hOff t y hy))
  have hMeas' : AEStronglyMeasurable (F' t) volume :=
    (hF'.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn
    hF'.continuousOn
  have hBound : ∀ᵐ y ∂(volume : Measure Y), ∀ s ∈ Metric.ball t 1,
      ‖F' s y‖ ≤ K.indicator (fun _ => C) y := by
    apply ae_of_all
    intro y s hs
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      exact hC (s, y) ⟨Metric.ball_subset_closedBall hs, hy⟩
    · rw [Set.indicator_of_notMem hy, hOff' s y hy, norm_zero]
  have hCInt : Integrable (K.indicator (fun _ => C)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet
  have hDae : ∀ᵐ y ∂(volume : Measure Y), ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun v => F v y) (F' s y) s :=
    ae_of_all _ fun y s _ => hD s y
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    (s := Metric.ball t 1) (x₀ := t) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall hMeas) hInt hMeas' hBound hCInt hDae).2

private lemma timeDerivative_energy_moment (T : X → ℝT[3, .down, .down])
    (hSmooth : ContDiff ℝ ∞ (linearizedStressComponent T τ τ))
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (hSource' : ∀ s y, y ∉ K →
      nativeTimeDerivativeStress T ((coordinates 3).symm (s, y)) = 0) (i j : Fin 3) :
    quadrupoleNativeEnergyMoment (nativeTimeDerivativeStress T) i j =
      deriv (quadrupoleNativeEnergyMoment T i j) := by
  funext t
  let e := Space.equivPi 3
  let Kc : Set Y := e '' K
  let p (s : ℝ) (y : Y) := (coordinates 3).symm (s, e.symm y)
  let h := linearizedStressComponent T τ τ
  let w (y : Y) := y i * y j
  let F (s : ℝ) (y : Y) := w y * h (p s y)
  let F' (s : ℝ) (y : Y) := w y * ∂_ τ h (p s y)
  have hCoord : Continuous (Function.uncurry p) :=
    (coordinates 3).symm.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  have hWeight : Continuous (fun z : ℝ × Y => w z.2) :=
    ((continuous_apply i).comp continuous_snd).mul ((continuous_apply j).comp continuous_snd)
  have hF : Continuous (Function.uncurry F) := hWeight.mul (hSmooth.continuous.comp hCoord)
  have hF' : Continuous (Function.uncurry F') :=
    hWeight.mul ((native_time_smooth hSmooth).continuous.comp hCoord)
  have hOff (s : ℝ) (y : Y) (hy : y ∉ Kc) : F s y = 0 := by
    have hyK : e.symm y ∉ K := fun hz => hy ⟨e.symm y, hz, e.apply_symm_apply y⟩
    simp [F, h, p, linearizedStressComponent, hSource s (e.symm y) hyK]
  have hOff' (s : ℝ) (y : Y) (hy : y ∉ Kc) : F' s y = 0 := by
    have hyK : e.symm y ∉ K := fun hz => hy ⟨e.symm y, hz, e.apply_symm_apply y⟩
    change w y * ∂_ τ (linearizedStressComponent T τ τ) (p s y) = 0
    rw [← timeDerivative_component]
    simp [p, linearizedStressComponent, hSource' s (e.symm y) hyK]
  have hPoint (s : ℝ) (y : Y) : HasDerivAt (fun v => F v y) (F' s y) s :=
    (native_time_line hSmooth s (e.symm y)).const_mul (w y)
  have hParam := compact_moment_parameter_hasDerivAt F F' Kc (hK.image e.continuous)
    t hF hF' hOff hOff' hPoint
  have hLeft : quadrupoleNativeEnergyMoment (nativeTimeDerivativeStress T) i j t = ∫ y, F' t y := by
    change (∫ y, w y * linearizedStressComponent (nativeTimeDerivativeStress T) τ τ (p t y)) = _
    simp only [timeDerivative_component, F', h]
  exact hLeft.trans hParam.deriv.symm

private lemma native_quadrupole_observer_exterior (n : QuadrupoleDirection) {R r : ℝ} (hR : 0 ≤ R)
    (hr : R < r) {K : Set (Space 3)} (hRadius : ∀ y ∈ K, ‖y‖ ≤ R) :
    quadrupoleNativeObserver n r ∉ K := by
  let e := Space.equivPi 3
  have hRep : Space.basis.repr (e.symm n.1) =
      (WithLp.toLp 2 n.1 : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    rw [Space.basis_repr_apply]
    rfl
  have hDirection : ‖e.symm n.1‖ = 1 := calc
    _ = ‖Space.basis.repr (e.symm n.1)‖ := (LinearIsometryEquiv.norm_map _ _).symm
    _ = _ := by
      rw [hRep, EuclideanSpace.norm_eq]
      change √(∑ i, ‖n.1 i‖ ^ 2) = 1
      simp only [Real.norm_eq_abs, sq_abs, n.2, Real.sqrt_one]
  intro hIn
  have hBound := hRadius (quadrupoleNativeObserver n r) hIn
  change ‖r • e.symm n.1‖ ≤ R at hBound
  rw [norm_smul, hDirection, Real.norm_eq_abs, abs_of_nonneg (hR.trans hr.le), mul_one] at hBound
  exact (not_le_of_gt hr) hBound

private lemma native_metric_timeDerivative_relation
    (G : ℝ) (T : X → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j p, linearizedStressComponent T i j p = linearizedStressComponent T j i p)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j p, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) p = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (Q : MetricPerturbation 3)
    (hQReg : ∀ i j, ContDiff ℝ ∞ (fun p => Q.traceReversed.hComp p i j))
    (hQSupp : ∀ i j, tsupport (fun p => Q.traceReversed.hComp p i j) ⊆
      (causalRelation 3).causalFuture (tsupport (nativeTimeDerivativeStress T)))
    (hQGauge : ∀ p j, IsLorenzGauge Q p j)
    (hQEinstein : ∀ p i j, linearizedEinstein Q p i j =
      (8 * Real.pi * G) * linearizedStressComponent (nativeTimeDerivativeStress T) i j p) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ t x, x ∉ K → ∀ i j,
        HasDerivAt (fun s => P.traceReversed.hComp ((coordinates 3).symm (s, x)) i j)
          (Q.traceReversed.hComp ((coordinates 3).symm (t, x)) i j) t := by
  obtain ⟨htReg, htSymm, htDiv, htPast, htSource⟩ :=
    timeDerivative_stress_regular T hSmooth hSymm hConserved hPast K hK hSource
  obtain ⟨Q₀, _, _, _, _, _, _, hQKernel, hUnique⟩ :=
    retarded_linearizedEinstein_pastCompact_spatial_kernel_exterior G (nativeTimeDerivativeStress T)
      htReg htSymm htPast htDiv K hK htSource
  have hQPast (i j : I) : (causalRelation 3).IsPastCompact
      (tsupport (fun p => Q.traceReversed.hComp p i j)) :=
    CausalRelation.IsPastCompact.mono _
      (CausalRelation.IsPastCompact.causalFuture _ (Minkowski.hasCompactCausalDiamonds 3) htPast)
      (isClosed_tsupport _) (hQSupp i j)
  have hQEq : Q = Q₀ := hUnique Q hQReg hQPast hQGauge hQEinstein
  obtain ⟨P, _, hReg, hSupport, hGauge, _, hEinstein, hDerivative, _⟩ :=
    retarded_linearizedEinstein_spatial_kernel_hasDerivAt G T hSmooth hSymm hPast hConserved
      K hK hSource
  refine ⟨P, hReg, hSupport, hGauge, hEinstein, ?_⟩
  intro t x hx i j
  rw [hQEq, (hQKernel t x hx i j).2]
  simp only [timeDerivative_component]
  exact hDerivative t x hx i j

private lemma quadrupoleTT_hasDerivAt (n : QuadrupoleDirection) (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (h : ∀ k l, HasDerivAt (fun s => A s k l) (B k l) t) (i j : Fin 3) :
    HasDerivAt (fun s => quadrupoleTT n (A s) i j) (quadrupoleTT n B i j) t := by
  have hAdd (a b : Matrix (Fin 3) (Fin 3) ℝ) :
      quadrupoleTT n (a + b) = quadrupoleTT n a + quadrupoleTT n b := by
    simp only [quadrupoleTT, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_div, add_smul]
    abel
  have hSmul (c : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) :
      quadrupoleTT n (c • a) = c • quadrupoleTT n a := by
    simp only [quadrupoleTT, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      smul_sub, smul_smul, mul_div_assoc]
  let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => quadrupoleTT n a i j
      map_add' := fun a b => congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (hAdd a b)
      map_smul' := fun c a => congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (hSmul c a) }
  let C := L.toContinuousLinearMap
  have hMatrix : HasDerivAt (fun s => (A s : Fin 3 → Fin 3 → ℝ)) (B : Fin 3 → Fin 3 → ℝ) t :=
    hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun l => h k l
  exact C.hasFDerivAt.comp_hasDerivAt t hMatrix

/-- Component error for the actual observation-time derivative of the native metric. -/
theorem retarded_linearizedEinstein_quadrupole_time_derivative_component_bound
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (n : QuadrupoleDirection) (R r B t : ℝ) (L : ℝ≥0)
    (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ y ∈ K, ‖y‖ ≤ R)
    (hAmplitude : ∀ i j s y, y ∈ K →
      |∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j))
        ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L (fun s =>
      ∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j)) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * deriv (fun s => P.traceReversed.hComp
            ((coordinates 3).symm (s, quadrupoleNativeObserver n r)) (Sum.inr i) (Sum.inr j)) t +
          2 * G * deriv (deriv (deriv (quadrupoleNativeEnergyMoment T i j))) (t - r)| ≤
            4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R) := by
  obtain ⟨htReg, htSymm, htDiv, htPast, htSource⟩ :=
    timeDerivative_stress_regular T hSmooth hSymm hConserved hPast K hK hSource
  obtain ⟨Q, hQReg, hQSupp, hQGauge, hQEinstein, hQBound⟩ :=
    retarded_linearizedEinstein_quadrupole_component_bound G (nativeTimeDerivativeStress T)
      htReg htSymm htPast htDiv K hK htSource n R r B t L hR hr hB hRadius
      (by intro i j s y hy; simpa only [timeDerivative_component] using hAmplitude i j s y hy)
      (by intro i j y hy; simpa only [timeDerivative_component] using hTime i j y hy)
  obtain ⟨P, hReg, hSupp, hGauge, hEinstein, hDerivative⟩ :=
    native_metric_timeDerivative_relation G T hSmooth hSymm hPast hConserved K hK hSource
      Q hQReg hQSupp hQGauge hQEinstein
  refine ⟨P, hReg, hSupp, hGauge, hEinstein, ?_⟩
  intro i j
  let x := quadrupoleNativeObserver n r
  have hx : x ∉ K := native_quadrupole_observer_exterior n hR hr hRadius
  have hSlope := (hDerivative t x hx (Sum.inr i) (Sum.inr j)).deriv
  have hMoment := timeDerivative_energy_moment T (hSmooth τ τ) K hK hSource htSource i j
  have hErr := hQBound i j
  rw [hMoment] at hErr
  change |r * deriv (fun s => P.traceReversed.hComp ((coordinates 3).symm (s, x))
      (Sum.inr i) (Sum.inr j)) t + 2 * G *
      deriv (deriv (deriv (quadrupoleNativeEnergyMoment T i j))) (t - r)| ≤ _
  rw [hSlope]
  exact hErr

/-- Transverse-traceless error for the actual time derivative of the native metric. -/
theorem retarded_linearizedEinstein_quadrupole_time_derivative_tt_bound
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (n : QuadrupoleDirection) (R r B t : ℝ) (L : ℝ≥0)
    (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ y ∈ K, ‖y‖ ≤ R)
    (hAmplitude : ∀ i j s y, y ∈ K →
      |∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j))
        ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L (fun s =>
      ∂_ τ (linearizedStressComponent T (Sum.inr i) (Sum.inr j)) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * deriv (fun s => quadrupoleTT n (fun k l =>
            P.traceReversed.hComp ((coordinates 3).symm (s, quadrupoleNativeObserver n r))
              (Sum.inr k) (Sum.inr l)) i j) t +
          2 * G * quadrupoleTT n (fun k l =>
            deriv (deriv (deriv (quadrupoleNativeEnergyMoment T k l))) (t - r)) i j| ≤
          quadrupoleNativeTTWeight n i j *
            (4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R)) := by
  obtain ⟨htReg, htSymm, htDiv, htPast, htSource⟩ :=
    timeDerivative_stress_regular T hSmooth hSymm hConserved hPast K hK hSource
  obtain ⟨Q, hQReg, hQSupp, hQGauge, hQEinstein, hQBound⟩ :=
    retarded_linearizedEinstein_quadrupole_tt_bound G (nativeTimeDerivativeStress T)
      htReg htSymm htPast htDiv K hK htSource n R r B t L hR hr hB hRadius
      (by intro i j s y hy; simpa only [timeDerivative_component] using hAmplitude i j s y hy)
      (by intro i j y hy; simpa only [timeDerivative_component] using hTime i j y hy)
  obtain ⟨P, hReg, hSupp, hGauge, hEinstein, hDerivative⟩ :=
    native_metric_timeDerivative_relation G T hSmooth hSymm hPast hConserved K hK hSource
      Q hQReg hQSupp hQGauge hQEinstein
  refine ⟨P, hReg, hSupp, hGauge, hEinstein, ?_⟩
  intro i j
  let x := quadrupoleNativeObserver n r
  have hx : x ∉ K := native_quadrupole_observer_exterior n hR hr hRadius
  let A (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun k l =>
    P.traceReversed.hComp ((coordinates 3).symm (s, x)) (Sum.inr k) (Sum.inr l)
  let D : Matrix (Fin 3) (Fin 3) ℝ := fun k l =>
    Q.traceReversed.hComp ((coordinates 3).symm (t, x)) (Sum.inr k) (Sum.inr l)
  have hEntry (k l : Fin 3) : HasDerivAt (fun s => A s k l) (D k l) t :=
    hDerivative t x hx (Sum.inr k) (Sum.inr l)
  have hSlope := (quadrupoleTT_hasDerivAt n A D t hEntry i j).deriv
  have hMoment (k l : Fin 3) := timeDerivative_energy_moment T (hSmooth τ τ) K hK hSource htSource k l
  have hErr := hQBound i j
  simp only [hMoment] at hErr
  change |r * deriv (fun s => quadrupoleTT n (A s) i j) t + 2 * G *
    quadrupoleTT n (fun k l => deriv (deriv (deriv (quadrupoleNativeEnergyMoment T k l))) (t - r))
      i j| ≤ _
  rw [hSlope]
  exact hErr

end Coelestis.GeneralRelativity
