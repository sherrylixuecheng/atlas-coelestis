import Coelestis.Electromagnetism.KirchhoffInitialVelocity
import Coelestis.Electromagnetism.KirchhoffCauchyProblem
import CoelestisShared.KirchhoffSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# EL-16 · Classical three-dimensional Kirchhoff Cauchy evolution

For arbitrary complex displacement of class (C^3) and velocity of class (C^2) on
three-dimensional Euclidean space and a positive speed, Physlib's normalized
spherical-mean Kirchhoff formula is jointly (C^2). It assumes the prescribed initial
displacement and velocity and satisfies the wave equation pointwise for all real times.
Compact parameter integration gives joint regularity, and oddness of the sine
propagator gives the traces at zero. For compactly supported data, convolution by
shrinking smooth bumps reduces the equation to the Schwartz-data theorem: the
constant-coefficient wave operator and Kirchhoff evolution commute with spatial
convolution. Locality on the sphere lets us insert a cutoff for general data.
-/

set_option autoImplicit false

open WaveEquation.Kirchhoff Sphere3
open MeasureTheory Set Filter
open scoped Topology Laplacian ContDiff

namespace Coelestis.Electromagnetism

private abbrev Spacetime := ℝ × Space 3

private lemma contDiff_uncurry_wavePropagator {n : ℕ∞} (c : ℝ) {f : Space 3 → ℂ}
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun p : Spacetime => wavePropagator c p.1 f p.2) := by
  let K : Set (Space 3) := Metric.sphere 0 1
  let μ := Measure.map (fun s : Sph => (s : Space 3)) sphereMeasure
  let F : Spacetime → Space 3 → ℂ := fun p y => f (p.2 + (c * p.1) • y)
  have hK : IsCompact K := isCompact_sphere 0 1
  have hsub : MeasurableEmbedding (fun s : Sph => (s : Space 3)) :=
    MeasurableEmbedding.subtypeVal hK.measurableSet
  have hμK : μ K = sphereMeasure Set.univ := by
    rw [hsub.map_apply]
    congr 1
    ext y
    simp [K]
  have hμ : μ K ≠ ⊤ := by
    rw [hμK, sphereMeasure_univ]
    exact ENNReal.ofReal_ne_top
  have hμr : μ.restrict K = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (mem_ae_map_iff hsub.measurable.aemeasurable hK.measurableSet).2
      (Eventually.of_forall fun y : Sph => y.property)
  have hF : ContDiff ℝ n (Function.uncurry F) := by
    change ContDiff ℝ n (fun p : Spacetime × Space 3 => f (p.1.2 + (c * p.1.1) • p.2))
    exact hf.comp (by fun_prop)
  have hI : ContDiff ℝ n (fun p => ∫ y in K, F p y ∂μ) :=
    hF.parametric_integral hK Subset.rfl hμ
  have hWeight : ContDiff ℝ n (fun p : Spacetime => ((p.1 / (4 * Real.pi) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const _)
  have hIntegral (p : Spacetime) :
      (∫ y in K, F p y ∂μ) = sphericalIntegral (c * p.1) f p.2 := by
    rw [hμr]
    exact hsub.integral_map (F p)
  simpa only [hIntegral, wavePropagator] using hWeight.mul hI

private lemma time_deriv_eq {u : Spacetime → ℂ} (hu : Differentiable ℝ u) (t : ℝ)
    (x : Space 3) :
    deriv (fun s => u (s, x)) t = fderiv ℝ u (t, x) (1, 0) := by
  have hd := ((hu (t, x)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using hd.deriv

private lemma contDiff_time_deriv {u : Spacetime → ℂ} (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 2 (fun p : Spacetime => deriv (fun t => u (t, p.2)) p.1) := by
  have h (p : Spacetime) : deriv (fun t => u (t, p.2)) p.1 = fderiv ℝ u p (1, 0) :=
    time_deriv_eq (hu.differentiable (by norm_num)) p.1 p.2
  simp only [h]
  exact (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_waveEvolution {c : ℝ} {a b : Space 3 → ℂ}
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (Function.uncurry (waveEvolution c a b)) := by
  have hA : ContDiff ℝ 3 (fun p : Spacetime => wavePropagator c p.1 a p.2) :=
    contDiff_uncurry_wavePropagator (n := 3) c ha
  have hB : ContDiff ℝ 2 (fun p : Spacetime => wavePropagator c p.1 b p.2) :=
    contDiff_uncurry_wavePropagator (n := 2) c hb
  exact (contDiff_time_deriv hA).add hB

private lemma contDiff_time_slice {n : ℕ∞} {u : Spacetime → ℂ} (hu : ContDiff ℝ n u)
    (x : Space 3) :
    ContDiff ℝ n (fun t : ℝ => u (t, x)) :=
  hu.comp (contDiff_prodMk_left x : ContDiff ℝ n (fun t : ℝ => (t, x)))

private lemma deriv_even_zero {f : ℝ → ℂ} (h : (fun t => f (-t)) = f) :
    deriv f 0 = 0 := by
  have he := congrFun (congrArg (fun g : ℝ → ℂ => deriv g) h) 0
  rw [deriv_comp_neg, neg_zero] at he
  linear_combination (-(1 / 2 : ℂ)) * he

private lemma deriv_odd_even {f : ℝ → ℂ} (h : (fun t => f (-t)) = -f) :
    (fun t => deriv f (-t)) = deriv f := by
  funext t
  have he := congrFun (congrArg (fun g : ℝ → ℂ => deriv g) h) t
  rw [deriv_comp_neg, deriv.neg] at he
  exact neg_injective he

private lemma waveEvolution_initial {c : ℝ} {a b : Space 3 → ℂ}
    (ha : ContDiff ℝ 3 a) (hb : Continuous b) (x : Space 3) :
    waveEvolution c a b 0 x = a x ∧
      HasDerivAt (fun t => waveEvolution c a b t x) (b x) 0 := by
  let A : ℝ → ℂ := fun t => wavePropagator c t a x
  have hA : ContDiff ℝ 3 A :=
    contDiff_time_slice (n := 3) (contDiff_uncurry_wavePropagator (n := 3) c ha) x
  have hOdd : (fun t => A (-t)) = -A := funext fun t => wavePropagator_neg c t a x
  have hZero : deriv (deriv A) 0 = 0 := deriv_even_zero (deriv_odd_even hOdd)
  have hD : HasDerivAt (deriv A) (deriv (deriv A) 0) 0 :=
    ((hA.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).differentiable_deriv_two 0).hasDerivAt
  rw [hZero] at hD
  constructor
  · simp only [waveEvolution, wavePropagator_zero, add_zero]
    exact (kirchhoff_propagator_initial_velocity c a ha.continuous x).deriv
  · have hB := kirchhoff_propagator_initial_velocity c b hb x
    have hAdd : HasDerivAt (fun t => deriv A t + wavePropagator c t b x) (0 + b x) 0 :=
      hD.add hB
    rw [zero_add] at hAdd
    exact hAdd

private lemma hasFDerivAt_compactIntegral {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [ProperSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Space 3)} (hK : IsCompact K) {F : P → Space 3 → E}
    {F' : P → Space 3 → P →L[ℝ] E} (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hD : ∀ p y, HasFDerivAt (fun q => F q y) (F' p y) p) (p : P) :
    HasFDerivAt (fun q => ∫ y in K, F q y) (∫ y in K, F' p y) p := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p 1).prod hK).exists_bound_of_continuousOn
    hF'.continuousOn
  have hFp (q : P) : IntegrableOn (F q) K volume :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  have hF'p : IntegrableOn (F' p) K volume :=
    (hF'.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F') (bound := fun _ => C)
    (Metric.ball_mem_nhds p one_pos) (Eventually.of_forall fun q => (hFp q).aestronglyMeasurable)
    (hFp p) hF'p.aestronglyMeasurable ?_ ?_ (Eventually.of_forall fun y q _ => hD q y)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy q hq
    exact hC (q, y) ⟨Metric.ball_subset_closedBall hq, hy⟩
  · exact (integrableOn_const hK.measure_ne_top : IntegrableOn (fun _ : Space 3 => C) K volume)

private noncomputable def shiftAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Space 3 → ℝ) (u : Spacetime → E) (p : Spacetime) : E :=
  ∫ y, w y • u (p.1, p.2 - y)

private lemma hasFDerivAt_shiftAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Space 3 → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) {u : Spacetime → E}
    (hu : ContDiff ℝ 1 u) (p : Spacetime) :
    HasFDerivAt (shiftAverage w u) (shiftAverage w (fderiv ℝ u) p) p := by
  let F : Spacetime → Space 3 → E := fun p y => w y • u (p.1, p.2 - y)
  let F' : Spacetime → Space 3 → Spacetime →L[ℝ] E :=
    fun p y => w y • fderiv ℝ u (p.1, p.2 - y)
  have huc := hu.continuous
  have huD := hu.continuous_fderiv (by norm_num)
  have hF : Continuous (Function.uncurry F) := by
    dsimp [F, Function.uncurry]
    fun_prop
  have hF' : Continuous (Function.uncurry F') := by
    dsimp [F', Function.uncurry]
    fun_prop
  have hD (p : Spacetime) (y : Space 3) : HasFDerivAt (fun q => F q y) (F' p y) p := by
    have hu' : HasFDerivAt u (fderiv ℝ u (p - (0, y))) (p - (0, y)) :=
      (hu.differentiable (by norm_num) _).hasFDerivAt
    have hshift (q : Spacetime) : q - (0, y) = (q.1, q.2 - y) := by
      rcases q with ⟨t, x⟩
      change (t - 0, x - y) = (t, x - y)
      rw [sub_zero]
    have hsub : HasFDerivAt (fun q : Spacetime => u (q - (0, y)))
        (fderiv ℝ u (p - (0, y))) p := (hasFDerivAt_comp_sub (0, y)).2 hu'
    have hs : HasFDerivAt (fun q : Spacetime => w y • u (q - (0, y)))
        (w y • fderiv ℝ u (p - (0, y))) p := hsub.const_smul (w y)
    simpa only [hshift, F, F'] using hs
  have hAvg (q : Spacetime) : shiftAverage w u q = ∫ y in tsupport w, F q y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hAvg' : shiftAverage w (fderiv ℝ u) p = ∫ y in tsupport w, F' p y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [F', image_eq_zero_of_notMem_tsupport hy]
  rw [show shiftAverage w u = _ from funext hAvg, hAvg']
  exact hasFDerivAt_compactIntegral hwc.isCompact hF hF' hD p

private lemma fderiv_shiftAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Space 3 → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) {u : Spacetime → E}
    (hu : ContDiff ℝ 1 u) :
    fderiv ℝ (shiftAverage w u) = shiftAverage w (fderiv ℝ u) :=
  funext fun p => (hasFDerivAt_shiftAverage hw hwc hu p).fderiv

private lemma integrable_shiftAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Space 3 → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w) {u : Spacetime → E}
    (hu : Continuous u) (p : Spacetime) :
    Integrable (fun y : Space 3 => w y • u (p.1, p.2 - y)) volume := by
  have hShift : Continuous (fun y : Space 3 => (p.1, p.2 - y)) :=
    continuous_const.prodMk (continuous_const.sub continuous_id)
  exact (hw.smul (hu.comp hShift)).integrable_of_hasCompactSupport hwc.smul_right

private lemma fderiv_shiftAverage_apply {w : Space 3 → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {u : Spacetime → ℂ} (hu : ContDiff ℝ 1 u) (d : Spacetime) :
    (fun p => fderiv ℝ (shiftAverage w u) p d) =
      shiftAverage w (fun p => fderiv ℝ u p d) := by
  have hcont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by norm_num)
  funext p
  rw [fderiv_shiftAverage hw hwc hu]
  have hi := integrable_shiftAverage hw hwc hcont p
  simp only [shiftAverage, ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.smul_apply]

private lemma iteratedFDeriv_two_direction {u : Spacetime → ℂ}
    (hu : Differentiable ℝ (fderiv ℝ u)) (p : Spacetime) (d : Fin 2 → Spacetime) :
    iteratedFDeriv ℝ 2 u p d = fderiv ℝ (fun q => fderiv ℝ u q (d 1)) p (d 0) := by
  let L := ContinuousLinearMap.apply ℝ ℂ (d 1)
  have hD : HasFDerivAt (fun q => fderiv ℝ u q (d 1))
      (L.comp (fderiv ℝ (fderiv ℝ u) p)) p :=
    L.hasFDerivAt.comp p (hu p).hasFDerivAt
  rw [iteratedFDeriv_two_apply, hD.fderiv]
  rfl

private lemma iteratedFDeriv_two_shiftAverage {w : Space 3 → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {u : Spacetime → ℂ} (hu : ContDiff ℝ 2 u)
    (p : Spacetime) (d : Fin 2 → Spacetime) :
    iteratedFDeriv ℝ 2 (shiftAverage w u) p d =
      ∫ y, w y • iteratedFDeriv ℝ 2 u (p.1, p.2 - y) d := by
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDavg : Differentiable ℝ (fderiv ℝ (shiftAverage w u)) := by
    rw [fderiv_shiftAverage hw hwc (hu.of_le (by norm_num))]
    exact fun q => (hasFDerivAt_shiftAverage hw hwc hDu q).differentiableAt
  rw [iteratedFDeriv_two_direction hDavg, fderiv_shiftAverage_apply hw hwc (hu.of_le (by norm_num))]
  have hdir : ContDiff ℝ 1 (fun q => fderiv ℝ u q (d 1)) := hDu.clm_apply contDiff_const
  rw [show fderiv ℝ (shiftAverage w (fun q => fderiv ℝ u q (d 1))) p (d 0) =
    shiftAverage w (fun q => fderiv ℝ (fun r => fderiv ℝ u r (d 1)) q (d 0)) p from
    congrFun (fderiv_shiftAverage_apply hw hwc hdir (d 0)) p]
  simp only [shiftAverage, iteratedFDeriv_two_direction (hDu.differentiable (by norm_num))]

private lemma iteratedFDeriv_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : Spacetime → ℂ} (hu : ContDiff ℝ 2 u) (L : V →L[ℝ] Spacetime) (a : Spacetime)
    (z : V) (v : Fin 2 → V) :
    iteratedFDeriv ℝ 2 (fun y => u (a + L y)) z v =
      iteratedFDeriv ℝ 2 u (a + L z) (fun i => L (v i)) := by
  have hf : ContDiff ℝ 2 (fun p => u (a + p)) := hu.comp (contDiff_const.add contDiff_id)
  have hh := L.iteratedFDeriv_comp_right hf z (i := 2) (by norm_num)
  rw [show (fun y => u (a + L y)) = (fun p => u (a + p)) ∘ L from rfl, hh]
  simp [iteratedFDeriv_comp_add_left]

private noncomputable def waveResidual (c : ℝ) (u : Spacetime → ℂ) (p : Spacetime) : ℂ :=
  iteratedFDeriv ℝ 2 u p (fun _ => (1, 0)) -
    (c : ℂ) ^ 2 * ∑ i : Fin 3, iteratedFDeriv ℝ 2 u p (fun _ => (0, Space.basis i))

private lemma waveResidual_eq (c : ℝ) {u : Spacetime → ℂ} (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : Space 3) :
    waveResidual c u (t, x) =
      deriv (fun τ => deriv (fun s => u (s, x)) τ) t -
        (c : ℂ) ^ 2 * Δ (fun y => u (t, y)) x := by
  have ht := iteratedFDeriv_slice hu (ContinuousLinearMap.inl ℝ ℝ (Space 3)) (0, x)
    t (fun _ => 1)
  have htime : iteratedFDeriv ℝ 2 u (t, x) (fun _ => (1, 0)) =
      deriv (fun τ => deriv (fun s => u (s, x)) τ) t := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ (n := 1), iteratedDeriv_one] using ht.symm
  have hspace (i : Fin 3) := iteratedFDeriv_slice hu
    (ContinuousLinearMap.inr ℝ ℝ (Space 3)) (t, 0) x (fun _ => Space.basis i)
  unfold waveResidual
  rw [htime, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ Space.basis]
  simp only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at hspace
  congr 2
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← hspace i]
  congr 1
  funext j
  fin_cases j <;> rfl

private lemma waveResidual_continuous (c : ℝ) {u : Spacetime → ℂ} (hu : ContDiff ℝ 2 u) :
    Continuous (waveResidual c u) := by
  have hd := hu.continuous_iteratedFDeriv'
  unfold waveResidual
  fun_prop

private lemma waveResidual_shiftAverage {w : Space 3 → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {u : Spacetime → ℂ} (hu : ContDiff ℝ 2 u) (c : ℝ)
    (p : Spacetime) :
    waveResidual c (shiftAverage w u) p = shiftAverage w (waveResidual c u) p := by
  let D := fun (d : Spacetime) (y : Space 3) =>
    w y • iteratedFDeriv ℝ 2 u (p.1, p.2 - y) (fun _ => d)
  have hd := hu.continuous_iteratedFDeriv'
  have hi (d : Spacetime) : Integrable (D d) := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [D]
      fun_prop
    · exact hwc.smul_right
  have his : Integrable (fun y => ∑ i : Fin 3, D (0, Space.basis i) y) :=
    integrable_finsetSum _ fun i _ => hi (0, Space.basis i)
  have hR : shiftAverage w (waveResidual c u) p =
      ∫ y, D (1, 0) y - (c : ℂ)^2 * ∑ i : Fin 3, D (0, Space.basis i) y := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    simp only [D, waveResidual, smul_sub, ← Finset.smul_sum, mul_smul_comm]
  rw [hR, integral_sub (hi _) (his.const_mul _), integral_const_mul,
    integral_finsetSum _ (fun i _ => hi (0, Space.basis i))]
  simp only [waveResidual, iteratedFDeriv_two_shiftAverage hw hwc hu, D]

private lemma wavePropagator_smooth (c : ℝ) (m : ContDiffBump (0 : Space 3))
    {f : Space 3 → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    (fun p : Spacetime => wavePropagator c p.1 (kirchhoffSmooth m f hf hfc) p.2) =
      shiftAverage (m.normed volume) (fun p => wavePropagator c p.1 f p.2) := by
  have hs : (⇑(kirchhoffSmooth m f hf hfc) : Space 3 → ℂ) =
      fun z => ∫ y, m.normed volume y • f (z - y) := funext (kirchhoffSmooth_apply m f hf hfc)
  funext p
  rw [hs]
  unfold wavePropagator shiftAverage
  rw [kirchhoff_mollifier_sphericalIntegral m hf, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_smul_comm _ _ _)

private lemma time_deriv_shiftAverage {w : Space 3 → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {u : Spacetime → ℂ} (hu : ContDiff ℝ 1 u) :
    (fun p : Spacetime => deriv (fun s => shiftAverage w u (s, p.2)) p.1) =
      shiftAverage w (fun p : Spacetime => deriv (fun s => u (s, p.2)) p.1) := by
  have hAvg : Differentiable ℝ (shiftAverage w u) :=
    fun p => (hasFDerivAt_shiftAverage hw hwc hu p).differentiableAt
  have h0 : (fun p : Spacetime => deriv (fun s => shiftAverage w u (s, p.2)) p.1) =
      fun p => fderiv ℝ (shiftAverage w u) p (1, 0) :=
    funext fun p => time_deriv_eq hAvg p.1 p.2
  have h1 : (fun p : Spacetime => deriv (fun s => u (s, p.2)) p.1) =
      fun p => fderiv ℝ u p (1, 0) :=
    funext fun p => time_deriv_eq (hu.differentiable (by norm_num)) p.1 p.2
  rw [h0, h1, fderiv_shiftAverage_apply hw hwc hu]

private lemma shiftAverage_add {w : Space 3 → ℝ} (hw : Continuous w)
    (hwc : HasCompactSupport w) {u v : Spacetime → ℂ} (hu : Continuous u) (hv : Continuous v) :
    shiftAverage w (fun p => u p + v p) = fun p => shiftAverage w u p + shiftAverage w v p := by
  funext p
  simp only [shiftAverage, smul_add]
  exact integral_add (integrable_shiftAverage hw hwc hu p) (integrable_shiftAverage hw hwc hv p)

private lemma waveEvolution_smooth (c : ℝ) (m : ContDiffBump (0 : Space 3))
    {a b : Space 3 → ℂ} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 2 b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) :
    Function.uncurry (waveEvolution c (kirchhoffSmooth m a ha.continuous hac)
      (kirchhoffSmooth m b hb.continuous hbc)) =
      shiftAverage (m.normed volume) (Function.uncurry (waveEvolution c a b)) := by
  let w := m.normed (volume : Measure (Space 3))
  let A : Spacetime → ℂ := fun p => wavePropagator c p.1 a p.2
  let B : Spacetime → ℂ := fun p => wavePropagator c p.1 b p.2
  let As : Spacetime → ℂ := fun p => wavePropagator c p.1
    (kirchhoffSmooth m a ha.continuous hac) p.2
  let Bs : Spacetime → ℂ := fun p => wavePropagator c p.1
    (kirchhoffSmooth m b hb.continuous hbc) p.2
  have hAs : As = shiftAverage w A := wavePropagator_smooth c m ha.continuous hac
  have hBs : Bs = shiftAverage w B := wavePropagator_smooth c m hb.continuous hbc
  have hA : ContDiff ℝ 3 A := contDiff_uncurry_wavePropagator (n := 3) c ha
  have hB : ContDiff ℝ 2 B := contDiff_uncurry_wavePropagator (n := 2) c hb
  have hw : Continuous w := m.continuous_normed
  have hwc : HasCompactSupport w := m.hasCompactSupport_normed
  have hTA := time_deriv_shiftAverage hw hwc (hA.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hAdd := shiftAverage_add hw hwc (contDiff_time_deriv hA).continuous hB.continuous
  change (fun p : Spacetime => deriv (fun s => As (s, p.2)) p.1 + Bs p) =
    shiftAverage w (fun p : Spacetime => deriv (fun s => A (s, p.2)) p.1 + B p)
  rw [hAs, hBs, hAdd]
  exact congrArg (fun f : Spacetime → ℂ => fun p => f p + shiftAverage w B p) hTA

private lemma waveResidual_compact {c : ℝ} (hc : 0 < c)
    {a b : Space 3 → ℂ} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 2 b)
    (hac : HasCompactSupport a) (hbc : HasCompactSupport b) (p : Spacetime) :
    waveResidual c (Function.uncurry (waveEvolution c a b)) p = 0 := by
  let B (j : ℕ) : ContDiffBump (0 : Space 3) :=
    ⟨1 / ((j : ℝ) + 1), 2 / ((j : ℝ) + 1), by positivity,
      div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
  let U := Function.uncurry (waveEvolution c a b)
  have hU : ContDiff ℝ 2 U := contDiff_waveEvolution ha hb
  have hB : Tendsto (fun j => (B j).rOut) atTop (𝓝 0) := by
    simpa only [B, div_eq_mul_inv, one_mul, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have hlim' : Tendsto (fun j => shiftAverage ((B j).normed volume) (waveResidual c U) p)
      atTop (𝓝 (waveResidual c U p)) :=
    kirchhoff_mollifier_tendsto hB
      ((waveResidual_continuous c hU).comp (continuous_const.prodMk continuous_id)) p.2
  have hzero (j : ℕ) : shiftAverage ((B j).normed volume) (waveResidual c U) p = 0 := by
    rw [← waveResidual_shiftAverage (B j).continuous_normed
      (B j).hasCompactSupport_normed hU, ← waveEvolution_smooth c (B j) ha hb hac hbc]
    let As := kirchhoffSmooth (B j) a ha.continuous hac
    let Bs := kirchhoffSmooth (B j) b hb.continuous hbc
    have hUs := contDiff_waveEvolution (As.smooth 3) (Bs.smooth 2) (c := c)
    have hp := ((kirchhoff_cauchy_problem hc As Bs).2.2 p.1 p.2).deriv
    rw [waveResidual_eq c hUs]
    exact sub_eq_zero.mpr hp
  rw [show (fun j => shiftAverage ((B j).normed volume) (waveResidual c U) p) =
    fun _ => 0 from funext hzero] at hlim'
  exact tendsto_nhds_unique hlim' tendsto_const_nhds

private lemma wavePropagator_plateau (c : ℝ) (hc : 0 < c) (f : Space 3 → ℂ)
    (ρ : ContDiffBump (0 : Space 3)) {t : ℝ} {x : Space 3}
    (h : ‖x‖ + c * |t| ≤ ρ.rIn) :
    wavePropagator c t (fun y => ρ y • f y) x = wavePropagator c t f x := by
  apply wavePropagator_eq_of_eq_on_sphere hc
  intro y hy
  have hnorm : ‖y‖ ≤ ρ.rIn := calc
    ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ρ.rIn := by rw [hy, add_comm]; exact h
  rw [ρ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm), one_smul]

private lemma waveResidual_local {c : ℝ} (hc : 0 < c)
    {a b : Space 3 → ℂ} (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 2 b) (p : Spacetime) :
    waveResidual c (Function.uncurry (waveEvolution c a b)) p = 0 := by
  let R := ‖p.2‖ + c * |p.1| + 1
  have hR : 0 < R := by
    dsimp [R]
    positivity
  let ρ : ContDiffBump (0 : Space 3) := ⟨R, R + 1, hR, by linarith⟩
  have hmask (q : Spacetime) (hq : ‖q.2‖ + c * |q.1| < R) :
      waveEvolution c (fun y => ρ y • a y) (fun y => ρ y • b y) q.1 q.2 =
        waveEvolution c a b q.1 q.2 := by
    have hneigh : ∀ᶠ s : ℝ in 𝓝 q.1, ‖q.2‖ + c * |s| < R :=
      (show Continuous (fun s : ℝ => ‖q.2‖ + c * |s|) by fun_prop).continuousAt.eventually_lt
        continuousAt_const hq
    have hEq : (fun s => wavePropagator c s (fun y => ρ y • a y) q.2) =ᶠ[𝓝 q.1]
        (fun s => wavePropagator c s a q.2) :=
      hneigh.mono fun _ hs => wavePropagator_plateau c hc a ρ hs.le
    unfold waveEvolution
    rw [hEq.deriv_eq, wavePropagator_plateau c hc b ρ hq.le]
  have hneigh : ∀ᶠ q : Spacetime in 𝓝 p, ‖q.2‖ + c * |q.1| < R :=
    (show Continuous (fun q : Spacetime => ‖q.2‖ + c * |q.1|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by dsimp [R]; linarith)
  have heq : Function.uncurry (waveEvolution c (fun y => ρ y • a y) (fun y => ρ y • b y))
      =ᶠ[𝓝 p] Function.uncurry (waveEvolution c a b) := hneigh.mono hmask
  unfold waveResidual
  rw [← ((heq.iteratedFDeriv ℝ 2).eq_of_nhds)]
  exact waveResidual_compact hc (ρ.contDiff.smul ha) (ρ.contDiff.smul hb)
    ρ.hasCompactSupport.smul_right ρ.hasCompactSupport.smul_right p

/-- The three-dimensional Kirchhoff evolution is a classical solution for arbitrary (C^3)
displacement and (C^2) velocity. -/
theorem kirchhoff_classical_cauchy_problem {c : ℝ} (hc : 0 < c) {a b : Space 3 → ℂ}
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 2 b) :
    ContDiff ℝ 2 (Function.uncurry (waveEvolution c a b)) ∧
      (∀ x, waveEvolution c a b 0 x = a x) ∧
      (∀ x, HasDerivAt (fun t => waveEvolution c a b t x) (b x) 0) ∧
      ∀ t x, HasDerivAt (fun τ => deriv (fun s => waveEvolution c a b s x) τ)
        ((c : ℂ) ^ 2 * Δ (waveEvolution c a b t) x) t := by
  let U : Spacetime → ℂ := Function.uncurry (waveEvolution c a b)
  have hU : ContDiff ℝ 2 U := contDiff_waveEvolution ha hb
  refine ⟨hU, ?_, ?_, ?_⟩
  · intro x
    exact (waveEvolution_initial (c := c) ha hb.continuous x).1
  · intro x
    exact (waveEvolution_initial (c := c) ha hb.continuous x).2
  · intro t x
    let u : ℝ → ℂ := fun s => U (s, x)
    have hSlice : ContDiff ℝ 2 u := contDiff_time_slice (n := 2) hU x
    have hD : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
      (hSlice.differentiable_deriv_two t).hasDerivAt
    have hPDE : deriv (deriv u) t = (c : ℂ) ^ 2 * Δ (waveEvolution c a b t) x := by
      have hZero : waveResidual c U (t, x) = 0 := waveResidual_local hc ha hb (t, x)
      rw [waveResidual_eq c hU] at hZero
      exact sub_eq_zero.mp hZero
    rw [hPDE] at hD
    exact hD

end Coelestis.Electromagnetism
