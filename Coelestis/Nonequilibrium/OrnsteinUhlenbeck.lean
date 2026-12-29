import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import StochasticCalculus.WienerIntegral

/-!
# NE-07 · Ornstein–Uhlenbeck process (proof)

Proofs of the statements in `CoelestisStatements/Nonequilibrium/OrnsteinUhlenbeck.lean`, under the
same names. Catalogue id NE-07.

**Proof sketch.** All three moment equations are linear first-order ODEs on `t ≥ 0`. For
`g' = a g` the product `g(t) e^{−at}` has zero right derivative, so it is constant on every
`[0, t]` (Mathlib `constant_of_has_deriv_right_zero`), giving `g(t) = g(0) e^{at}`. The mean is
this with `a = −γ`; the variance is this for `g = Σ − D/γ` with `a = −2γ`; the stationary
autocorrelation is this for `t ≥ 0` with `C(0) = D/γ`, extended to `t < 0` by evenness. The limits
follow from `e^{−kt} → 0` for `k > 0`. A constant variance forces `(Σ(0) − D/γ)(1 − e^{−2γ}) = 0`,
and `e^{−2γ} ≠ 1`. The stationary density is Mathlib's `gaussianPDFReal 0 (D/γ)`; mass, mean and
variance come from `integral_gaussianPDFReal_eq_one`, `integral_gaussianReal_eq_integral_smul` and
`variance_fun_id_gaussianReal`, as in NE-02. Its derivative is `p' = −(γ/D) x p`, which gives the
zero flux, and differentiating `γ x p + D p'` once more gives the stationary Fokker–Planck
equation.
-/

namespace Coelestis.Nonequilibrium

open Real Filter Topology Set MeasureTheory ProbabilityTheory

private lemma linear_ode_Ici {a : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → HasDerivWithinAt g (a * g t) (Ici 0) t) :
    ∀ t, 0 ≤ t → g t = g 0 * Real.exp (a * t) := by
  intro t ht
  set h : ℝ → ℝ := fun s => g s * Real.exp (-(a * s)) with hh
  have hderiv : ∀ s, 0 ≤ s → HasDerivWithinAt h 0 (Ici 0) s := by
    intro s hs
    have he : HasDerivWithinAt (fun s => Real.exp (-(a * s))) (Real.exp (-(a * s)) * (-(a * 1)))
        (Ici 0) s :=
      (((hasDerivAt_id s).const_mul a).neg.exp).hasDerivWithinAt
    convert (hg s hs).mul he using 1
    ring
  have hcont : ContinuousOn h (Icc 0 t) := fun s hs =>
    ((hderiv s hs.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hc := constant_of_has_deriv_right_zero hcont
    (fun s hs => (hderiv s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩
  simp only [hh, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  have := congrArg (· * Real.exp (a * t)) hc
  simp only [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  exact this

/-- **Mean relaxation.** A solution of the mean equation `dm/dt = −γ m` on `t ≥ 0` is
`m(t) = m(0) e^{−γt}`. -/
theorem ou_mean_eq {γ : ℝ} {m : ℝ → ℝ}
    (hMean : ∀ t, 0 ≤ t → HasDerivWithinAt m (-γ * m t) (Ici 0) t) :
    ∀ t, 0 ≤ t → m t = m 0 * Real.exp (-γ * t) :=
  linear_ode_Ici hMean

private lemma tendsto_exp_neg_mul {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t => Real.exp (-k * t)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -k * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by linarith)
  exact Real.tendsto_exp_atBot.comp h

/-- The mean decays to zero for `γ > 0`. -/
theorem ou_mean_tendsto {γ : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ)
    (hMean : ∀ t, 0 ≤ t → HasDerivWithinAt m (-γ * m t) (Ici 0) t) :
    Tendsto m atTop (𝓝 0) := by
  have h := (tendsto_exp_neg_mul hγ).const_mul (m 0)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (ou_mean_eq hMean t ht).symm

/-- **Variance relaxation.** A solution of `dΣ/dt = −2γ Σ + 2D` on `t ≥ 0` is
`Σ(t) = D/γ + (Σ(0) − D/γ) e^{−2γt}`. -/
theorem ou_variance_eq {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    ∀ t, 0 ≤ t → S t = D / γ + (S 0 - D / γ) * Real.exp (-2 * γ * t) := by
  have hg : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => S s - D / γ)
      (-2 * γ * (S t - D / γ)) (Ici 0) t := by
    intro t ht
    convert (hVar t ht).sub_const (D / γ) using 1
    field_simp
    ring
  intro t ht
  have := linear_ode_Ici hg t ht
  linarith

/-- **Unique stationary variance.** A solution of the variance equation is constant in time
exactly when it starts at `D/γ`. -/
theorem ou_variance_stationary_iff {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    (∀ t, 0 ≤ t → S t = S 0) ↔ S 0 = D / γ := by
  constructor
  · intro hconst
    have h1 := ou_variance_eq hγ hVar 1 zero_le_one
    rw [hconst 1 zero_le_one] at h1
    have hne : Real.exp (-2 * γ * 1) ≠ 1 := by
      rw [Ne, Real.exp_eq_one_iff]; nlinarith
    have : (S 0 - D / γ) * (1 - Real.exp (-2 * γ * 1)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd (by linarith : Real.exp (-2 * γ * 1) = 1) hne
  · intro h0 t ht
    rw [ou_variance_eq hγ hVar t ht, h0]
    ring

/-- **Approach to the stationary variance.** Every solution tends to `D/γ`. -/
theorem ou_variance_tendsto {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    Tendsto S atTop (𝓝 (D / γ)) := by
  have h := ((tendsto_exp_neg_mul (by linarith : 0 < 2 * γ)).const_mul (S 0 - D / γ)).const_add
    (D / γ)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [ou_variance_eq hγ hVar t ht]
  ring_nf

/-- **Stationary autocorrelation.** An even function `C` with `C(0) = D/γ` that obeys the
regression equation `dC/dt = −γ C` on `t ≥ 0` is `C(t) = (D/γ) e^{−γ|t|}`. -/
theorem ou_stationary_autocorrelation {γ D : ℝ} {C : ℝ → ℝ} (hγ : 0 < γ)
    (hEven : ∀ t, C (-t) = C t) (hC0 : C 0 = D / γ)
    (hReg : ∀ t, 0 ≤ t → HasDerivWithinAt C (-γ * C t) (Ici 0) t) :
    ∀ t, C t = D / γ * Real.exp (-γ * |t|) := by
  intro t
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, linear_ode_Ici hReg t ht, hC0]
  · rw [← hEven t, abs_of_nonpos ht, linear_ode_Ici hReg (-t) (by linarith), hC0]

/-- The stationary Ornstein–Uhlenbeck density `p(x) = exp(−γx²/(2D)) / √(2πD/γ)`: the centred
Gaussian with variance `D/γ`. -/
noncomputable def ouStationaryDensity (γ D x : ℝ) : ℝ :=
  Real.exp (-γ * x ^ 2 / (2 * D)) / Real.sqrt (2 * π * D / γ)

/-- The stationary density is strictly positive. -/
theorem ouStationaryDensity_pos {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    0 < ouStationaryDensity γ D x := by
  unfold ouStationaryDensity
  have : 0 < 2 * π * D / γ := by positivity
  positivity

private lemma ouStationaryDensity_eq_gaussianPDFReal {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ouStationaryDensity γ D = gaussianPDFReal 0 (Real.toNNReal (D / γ)) := by
  funext x
  have h : ((Real.toNNReal (D / γ) : NNReal) : ℝ) = D / γ := Real.coe_toNNReal _ (by positivity)
  rw [gaussianPDFReal, h, ouStationaryDensity, div_eq_inv_mul, sub_zero]
  congr 2
  · ring_nf
  · field_simp

private lemma var_ne_zero {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) : Real.toNNReal (D / γ) ≠ 0 := by
  simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity

private lemma ouStationaryDensity_hasDerivAt {γ D : ℝ} (hD : 0 < D) (x : ℝ) :
    HasDerivAt (ouStationaryDensity γ D) (-(γ / D) * x * ouStationaryDensity γ D x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -γ * y ^ 2 / (2 * D)) (-γ * (2 * x) / (2 * D)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul (-γ)).div_const (2 * D)
    simpa using this
  have h2 := (h1.exp).div_const (Real.sqrt (2 * π * D / γ))
  refine h2.congr_deriv ?_
  simp only [ouStationaryDensity]
  field_simp

/-- **Zero probability flux.** `γ x p(x) + D p'(x) = 0` at every `x`. -/
theorem ouStationaryDensity_zero_flux {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    γ * x * ouStationaryDensity γ D x + D * deriv (ouStationaryDensity γ D) x = 0 := by
  rw [(ouStationaryDensity_hasDerivAt hD x).deriv]
  field_simp
  ring

/-- **Stationary Fokker–Planck equation.** The density is `C²` and
`∂ₓ(γ x p) + D ∂ₓ² p = 0` at every `x`. -/
theorem ouStationaryDensity_fokkerPlanck {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    ContDiff ℝ 2 (ouStationaryDensity γ D) ∧
      deriv (fun y => γ * y * ouStationaryDensity γ D y) x +
        D * deriv (deriv (ouStationaryDensity γ D)) x = 0 := by
  refine ⟨by unfold ouStationaryDensity; fun_prop, ?_⟩
  have hd : deriv (ouStationaryDensity γ D) = fun y => -(γ / D) * y * ouStationaryDensity γ D y :=
    funext fun y => (ouStationaryDensity_hasDerivAt hD y).deriv
  have hp : HasDerivAt (fun y => y * ouStationaryDensity γ D y)
      (1 * ouStationaryDensity γ D x + x * (-(γ / D) * x * ouStationaryDensity γ D x)) x :=
    (hasDerivAt_id x).mul (ouStationaryDensity_hasDerivAt hD x)
  have e1 : (fun y => γ * y * ouStationaryDensity γ D y) =
      fun y => γ * (y * ouStationaryDensity γ D y) := funext fun y => by ring
  have e2 : (fun y => -(γ / D) * y * ouStationaryDensity γ D y) =
      fun y => -(γ / D) * (y * ouStationaryDensity γ D y) := funext fun y => by ring
  rw [hd, e1, e2, (hp.const_mul γ).deriv, (hp.const_mul (-(γ / D))).deriv]
  field_simp
  ring

/-- The stationary density has total mass one. -/
theorem ouStationaryDensity_integral {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, ouStationaryDensity γ D x = 1 := by
  rw [ouStationaryDensity_eq_gaussianPDFReal hγ hD]
  exact integral_gaussianPDFReal_eq_one 0 (var_ne_zero hγ hD)

/-- The stationary law has mean zero. -/
theorem ouStationaryDensity_mean {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, x * ouStationaryDensity γ D x = 0 := by
  have := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x : ℝ => x)
    (var_ne_zero hγ hD)
  rw [ouStationaryDensity_eq_gaussianPDFReal hγ hD]
  simp only [smul_eq_mul] at this
  simp_rw [mul_comm _ (gaussianPDFReal _ _ _)]
  rw [← this]
  simp

/-- The stationary law has variance `D/γ`, the limit of every solution of the variance
equation. -/
theorem ouStationaryDensity_variance {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, x ^ 2 * ouStationaryDensity γ D x = D / γ := by
  have := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x : ℝ => x ^ 2)
    (var_ne_zero hγ hD)
  rw [ouStationaryDensity_eq_gaussianPDFReal hγ hD]
  simp only [smul_eq_mul] at this
  simp_rw [mul_comm _ (gaussianPDFReal _ _ _)]
  rw [← this]
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 (Real.toNNReal (D / γ)))
    (X := fun x : ℝ => x) measurable_id.aemeasurable (by simp)
  rw [variance_fun_id_gaussianReal, Real.coe_toNNReal _ (by positivity)] at hv
  exact hv.symm

/-! ### The process: variation-of-constants Wiener integral (NE-07.13–NE-07.17)

Started at `x(0) = 0`, the solution of `dx = −γ x dt + √(2D) dB` is the variation-of-constants
Wiener integral `x(t) = √(2D) ∫₀ᵗ e^{−γ(t−s)} dB_s`. The kernel `s ↦ e^{−γ(t−s)} 1_{(0,t]}(s)` is
square integrable on the time axis; the Wiener integral `J₁` of the vendored StochasticCalculus
library (an isometry `L²(ℝ≥0) → L²(P)` with `J₁ 1_{(0,t]} = B t`) maps it to a centred Gaussian
variable. The kernel Gram matrix gives the law `N(0, (D/γ)(1 − e^{−2γt}))` at every time and the
covariance `(D/γ)(e^{−γ|t−s|} − e^{−γ(s+t)})`, which tends to the stationary
`(D/γ) e^{−γτ}` at fixed lag `τ`. An `L²` representative `F` of the kernel is passed with the
hypothesis `F =ᵐ ouKernel γ t`; `ouKernel_memLp` supplies one. -/

section Process

open scoped NNReal InnerProductSpace
open ProbabilityTheory StochasticCalculus

/-- The variation-of-constants kernel `s ↦ e^{−γ(t−s)} 1_{(0,t]}(s)` on the time axis `ℝ≥0`. -/
noncomputable def ouKernel (γ : ℝ) (t : ℝ≥0) (s : ℝ≥0) : ℝ :=
  (Set.Ioc (0 : ℝ) t).indicator (fun y => Real.exp (-(γ * ((t : ℝ) - y)))) (s : ℝ)

/-- The kernel is square integrable on the time axis. -/
theorem ouKernel_memLp (γ : ℝ) (t : ℝ≥0) :
    MemLp (ouKernel γ t) 2 nonnegativeLebesgueMeasure := by
  have hEq : ouKernel γ t =
      (Set.Ioc (0 : ℝ≥0) t).indicator (fun s : ℝ≥0 => Real.exp (-(γ * ((t : ℝ) - s)))) := by
    funext s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
    · have hs' : (s : ℝ) ∈ Set.Ioc (0 : ℝ) t :=
        ⟨NNReal.coe_pos.2 hs.1, NNReal.coe_le_coe.2 hs.2⟩
      simp only [ouKernel, Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    · have hs' : (s : ℝ) ∉ Set.Ioc (0 : ℝ) t := fun h =>
        hs ⟨NNReal.coe_pos.1 h.1, NNReal.coe_le_coe.1 h.2⟩
      simp only [ouKernel, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
  rw [hEq, memLp_indicator_iff_restrict
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ≥0) t)).nullMeasurableSet]
  have : IsFiniteMeasure (nonnegativeLebesgueMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    isFiniteMeasure_restrict.mpr (nonnegativeLebesgueMeasure_Ioc_ne_top 0 t)
  have hcont : Continuous fun s : ℝ≥0 => Real.exp (-(γ * ((t : ℝ) - s))) := by fun_prop
  refine MemLp.of_bound hcont.measurable.aestronglyMeasurable (Real.exp (|γ| * t)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
  have hst : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hs.2
  have hs0 : (0 : ℝ) ≤ s := s.coe_nonneg
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have h1 : -γ * ((t : ℝ) - s) ≤ |γ| * ((t : ℝ) - s) :=
    mul_le_mul_of_nonneg_right (neg_le_abs γ) (by linarith)
  have h2 : |γ| * ((t : ℝ) - s) ≤ |γ| * t :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg γ)
  linarith

/-- Gram matrix of the kernels: `⟨k_s, k_t⟩ = (e^{−γ|t−s|} − e^{−γ(s+t)}) / (2γ)`. -/
theorem ouKernel_inner {γ : ℝ} (hγ : 0 < γ) (s t : ℝ≥0)
    (F G : Lp ℝ 2 nonnegativeLebesgueMeasure)
    (hF : F =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ s)
    (hG : G =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ t) :
    ⟪F, G⟫_ℝ =
      (Real.exp (-(γ * |(t : ℝ) - s|)) - Real.exp (-(γ * ((s : ℝ) + t)))) / (2 * γ) := by
  set m : ℝ := min (s : ℝ) t with hm
  set g : ℝ → ℝ := (Set.Ioc (0 : ℝ) m).indicator
    (fun y => Real.exp (-(γ * ((s : ℝ) + t))) * Real.exp (2 * γ * y)) with hg
  have hprod : ∀ᵐ x ∂nonnegativeLebesgueMeasure, ⟪F x, G x⟫_ℝ = g (x : ℝ) := by
    filter_upwards [hF, hG] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial]
    simp only [ouKernel, hg, hm, Set.indicator, Set.mem_Ioc, le_min_iff]
    split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
      first
        | (rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
        | (exfalso; tauto)
        | simp
  rw [L2.inner_def, integral_congr_ae hprod]
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hm0 : 0 ≤ m := le_min s.coe_nonneg t.coe_nonneg
  have hconv : ∫ x, g (x : ℝ) ∂nonnegativeLebesgueMeasure =
      ∫ y in Set.range ((↑) : ℝ≥0 → ℝ), g y := by
    rw [← hemb.map_comap, hemb.integral_map]
    rfl
  have hrange : Set.range ((↑) : ℝ≥0 → ℝ) ∩ Set.Ioc 0 m = Set.Ioc 0 m := by
    refine Set.inter_eq_right.2 fun y hy => ⟨⟨y, hy.1.le⟩, rfl⟩
  rw [hconv, hg, setIntegral_indicator measurableSet_Ioc, hrange,
    ← intervalIntegral.integral_of_le hm0, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y => Real.exp y) (by positivity : 2 * γ ≠ 0),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  have hexp : Real.exp (-(γ * ((s : ℝ) + t))) * Real.exp (2 * γ * m) =
      Real.exp (-(γ * |(t : ℝ) - s|)) := by
    rw [← Real.exp_add]
    congr 1
    rcases le_total (s : ℝ) t with hst | hst
    · rw [hm, min_eq_left hst, abs_of_nonneg (sub_nonneg.2 hst)]
      ring
    · rw [hm, min_eq_right hst, abs_of_nonpos (by linarith)]
      ring
  rw [← hexp]
  field_simp

/-- **Gaussian law at time `t`.** With `x(0) = 0`, the variation-of-constants solution
`x(t) = √(2D) J₁(k_t)` has law `N(0, (D/γ)(1 − e^{−2γt}))`. -/
theorem ouWiener_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D)
    (t : ℝ≥0) (F : Lp ℝ 2 nonnegativeLebesgueMeasure)
    (hF : F =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ t) :
    P.map (fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω) =
      gaussianReal 0 (D / γ * (1 - Real.exp (-(2 * γ * t)))).toNNReal := by
  have hJ := map_wienerIntegral_eq_gaussianReal hB F
  have hmeas : Measurable (wienerIntegral hB F) := (Lp.stronglyMeasurable _).measurable
  have hcomp : (fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω) =
      (fun x => Real.sqrt (2 * D) * x) ∘ (wienerIntegral hB F) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_mul _) hmeas, hJ, gaussianReal_map_const_mul,
    mul_zero]
  congr 1
  have hn : ((‖F‖₊ ^ 2 : ℝ≥0) : ℝ) = (1 - Real.exp (-(2 * γ * t))) / (2 * γ) := by
    have h2 : -(γ * ((t : ℝ) + t)) = -(2 * γ * t) := by ring
    rw [NNReal.coe_pow, coe_nnNorm, ← real_inner_self_eq_norm_sq,
      ouKernel_inner hγ t t F F hF hF, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero, h2]
  have hnn : 0 ≤ D / γ * (1 - Real.exp (-(2 * γ * t))) := by
    refine mul_nonneg (div_nonneg hD hγ.le) (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_))
    have : (0 : ℝ) ≤ 2 * γ * t := by positivity
    linarith
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_mk, hn, Real.sq_sqrt (by linarith), Real.coe_toNNReal _ hnn]
  field_simp

/-- **Covariance.** With `x(0) = 0`,
`Cov(x(s), x(t)) = (D/γ)(e^{−γ|t−s|} − e^{−γ(s+t)})`. -/
theorem ouWiener_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D)
    (s t : ℝ≥0) (F G : Lp ℝ 2 nonnegativeLebesgueMeasure)
    (hF : F =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ s)
    (hG : G =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ t) :
    cov[fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω,
        fun ω => Real.sqrt (2 * D) * wienerIntegral hB G ω; P] =
      D / γ * (Real.exp (-(γ * |(t : ℝ) - s|)) - Real.exp (-(γ * ((s : ℝ) + t)))) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_eq_sub (Lp.memLp _) (Lp.memLp _), integral_wienerIntegral, integral_wienerIntegral]
  have hinner := inner_wienerIntegral hB F G
  rw [L2.inner_def] at hinner
  have hprod : ∫ ω, (⇑(wienerIntegral hB F) * ⇑(wienerIntegral hB G)) ω ∂P = ⟪F, G⟫_ℝ := by
    rw [← hinner]
    congr 1
    funext ω
    rw [RCLike.inner_apply, conj_trivial, Pi.mul_apply, mul_comm]
  rw [hprod, ouKernel_inner hγ s t F G hF hG]
  have hsq : Real.sqrt (2 * D) * Real.sqrt (2 * D) = 2 * D := Real.mul_self_sqrt (by linarith)
  rw [← mul_assoc, hsq]
  field_simp
  ring

/-- **Relaxation to the stationary correlation.** At fixed lag `τ`, the covariance of the
solution started at `x(0) = 0` tends to the stationary `(D/γ) e^{−γτ}` as the earlier time grows;
at `τ = 0` the variance tends to `D/γ`. -/
theorem ouWiener_covariance_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D)
    (F : ℝ≥0 → Lp ℝ 2 nonnegativeLebesgueMeasure)
    (hF : ∀ t, F t =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ t) (τ : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 =>
        cov[fun ω => Real.sqrt (2 * D) * wienerIntegral hB (F s) ω,
          fun ω => Real.sqrt (2 * D) * wienerIntegral hB (F (s + τ)) ω; P])
      atTop (𝓝 (D / γ * Real.exp (-(γ * τ)))) := by
  have hcov : ∀ s : ℝ≥0,
      cov[fun ω => Real.sqrt (2 * D) * wienerIntegral hB (F s) ω,
        fun ω => Real.sqrt (2 * D) * wienerIntegral hB (F (s + τ)) ω; P] =
      D / γ * (Real.exp (-(γ * τ)) - Real.exp (-(γ * ((s : ℝ) + ((s + τ : ℝ≥0) : ℝ))))) := by
    intro s
    rw [ouWiener_covariance hB hγ hD s (s + τ) (F s) (F (s + τ)) (hF s) (hF (s + τ))]
    congr 3
    rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg τ.coe_nonneg]
  simp_rw [hcov]
  have hcoe : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  have hlin : Tendsto (fun s : ℝ≥0 => γ * ((s : ℝ) + ((s + τ : ℝ≥0) : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono (fun s => ?_) (hcoe.const_mul_atTop hγ)
    have := s.coe_nonneg
    have := τ.coe_nonneg
    rw [NNReal.coe_add]
    nlinarith
  have hdecay := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have := (tendsto_const_nhds (x := Real.exp (-(γ * τ)))).sub hdecay
  simpa using this.const_mul (D / γ)

end Process

-- ==== appended: R-GR09-GR20-NE07 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## NE-07.18–NE-07.19 · The stationary Ornstein–Uhlenbeck process

With a random initial value `X₀ ~ N(0, D/γ)` independent of the driving noise, the
variation-of-constants solution `x(t) = e^{−γt} X₀ + √(2D) J₁(k_t)` has the stationary law
`N(0, D/γ)` at every time and the covariance `(D/γ) e^{−γ|t−s|}`, which depends only on the lag.
Independence from the noise `B` passes to every Wiener integral because `J₁(f)` is an `L²` limit
of finite combinations of the `B t`, and the functions measurable with respect to `σ(B)` form a
closed subspace of `L²(P)`. -/

section Stationary

open scoped NNReal InnerProductSpace
open ProbabilityTheory StochasticCalculus

private lemma wienerIntegral_aestronglyMeasurable_noise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBmeas : ∀ t, Measurable (B t)) (F : Lp ℝ 2 nonnegativeLebesgueMeasure) :
    AEStronglyMeasurable[MeasurableSpace.comap (fun ω t => B t ω) inferInstance]
      (wienerIntegral hB F) P := by
  have hΦ : Measurable (fun ω t => B t ω) := Measurable.of_eval hBmeas
  have hm : MeasurableSpace.comap (fun ω t => B t ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
    measurable_iff_comap_le.1 hΦ
  have hBt : ∀ t, brownianLp hB t ∈
      lpMeas ℝ ℝ (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) 2 P := by
    intro t
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    have hmeas : Measurable[MeasurableSpace.comap (fun ω t => B t ω) inferInstance] (B t) :=
      (measurable_pi_apply t).comp (comap_measurable (fun ω t => B t ω))
    exact hmeas.stronglyMeasurable.aestronglyMeasurable.congr (coeFn_brownianLp hB t).symm
  have hclosed : IsClosed {f : Lp ℝ 2 nonnegativeLebesgueMeasure |
      wienerIntegral hB f ∈ {g : Lp ℝ 2 P |
        AEStronglyMeasurable[MeasurableSpace.comap (fun ω t => B t ω) inferInstance] g P}} :=
    (isClosed_aestronglyMeasurable hm).preimage (wienerIntegral hB).continuous
  refine denseRange_stepToLp.induction_on (p := fun f =>
    wienerIntegral hB f ∈ {g : Lp ℝ 2 P |
      AEStronglyMeasurable[MeasurableSpace.comap (fun ω t => B t ω) inferInstance] g P}) F
    hclosed ?_
  intro v
  simp only [Set.mem_setOf_eq, wienerIntegral_stepToLp]
  rw [← mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ), stepToRandom,
    Finsupp.linearCombination_apply]
  exact Submodule.finsuppSum_mem _ _ _ _ fun t _ => Submodule.smul_mem _ _ (hBt t)

/-- An initial value independent of the noise `B` is independent of every Wiener integral. -/
private lemma indepFun_wienerIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hBmeas : ∀ t, Measurable (B t)) {X₀ : Ω → ℝ}
    (hIndep : IndepFun X₀ (fun ω t => B t ω) P) (F : Lp ℝ 2 nonnegativeLebesgueMeasure) :
    IndepFun X₀ (wienerIntegral hB F) P := by
  have hY := wienerIntegral_aestronglyMeasurable_noise hB hBmeas F
  have hY'm : Measurable[MeasurableSpace.comap (fun ω t => B t ω) inferInstance] (hY.mk _) :=
    hY.stronglyMeasurable_mk.measurable
  have hI : Indep (MeasurableSpace.comap X₀ inferInstance)
      (MeasurableSpace.comap (fun ω t => B t ω) inferInstance) P := hIndep
  have h1 : IndepFun X₀ (hY.mk _) P :=
    indep_of_indep_of_le_right hI (measurable_iff_comap_le.1 hY'm)
  exact h1.congr (ae_eq_refl _) hY.ae_eq_mk.symm

/-- **NE-07.18 · Stationary law.** If the initial value `X₀ ~ N(0, D/γ)` is independent of the
noise `B`, then `x(t) = e^{−γt} X₀ + √(2D) J₁(k_t)` has law `N(0, D/γ)` for every `t ≥ 0`. -/
theorem ouStationary_map_eq_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBmeas : ∀ t, Measurable (B t))
    {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D) {X₀ : Ω → ℝ}
    (hX₀ : HasLaw X₀ (gaussianReal 0 (D / γ).toNNReal) P)
    (hIndep : IndepFun X₀ (fun ω t => B t ω) P) (t : ℝ≥0)
    (F : Lp ℝ 2 nonnegativeLebesgueMeasure)
    (hF : F =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ t) :
    P.map (fun ω => Real.exp (-(γ * t)) * X₀ ω + Real.sqrt (2 * D) * wienerIntegral hB F ω) =
      gaussianReal 0 (D / γ).toNNReal := by
  set c := Real.exp (-(γ * t))
  have hJm : Measurable (wienerIntegral hB F) := (Lp.stronglyMeasurable _).measurable
  have hlaw1 := HasLaw.fun_comp (Y := fun x => c * x)
      ⟨(measurable_const_mul c).aemeasurable, gaussianReal_map_const_mul c⟩ hX₀
  have hlaw2 : HasLaw (fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω)
      (gaussianReal 0 (D / γ * (1 - Real.exp (-(2 * γ * t)))).toNNReal) P :=
    ⟨((measurable_const_mul _).comp hJm).aemeasurable,
      ouWiener_map_eq_gaussianReal hB hγ hD t F hF⟩
  have hind : IndepFun (fun ω => c * X₀ ω)
      (fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω) P :=
    (indepFun_wienerIntegral hB hBmeas hIndep F).comp (measurable_const_mul c)
      (measurable_const_mul _)
  have h := gaussianReal_add_gaussianReal_of_indepFun hind hlaw1 hlaw2
  rw [show (fun ω => c * X₀ ω + Real.sqrt (2 * D) * wienerIntegral hB F ω) =
    (fun ω => c * X₀ ω) + (fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω) from rfl, h]
  have hq : 0 ≤ D / γ := div_nonneg hD hγ.le
  have he : Real.exp (-(2 * γ * t)) = c ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h1 : 0 ≤ 1 - Real.exp (-(2 * γ * t)) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ 2 * γ * t := by positivity
    linarith
  congr 1
  · ring
  · apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    rw [Real.coe_toNNReal _ hq, Real.coe_toNNReal _ (mul_nonneg hq h1), he]
    ring

/-- **NE-07.19 · Stationary covariance.** Under the same hypotheses,
`Cov(x(s), x(t)) = (D/γ) e^{−γ|t−s|}`, a function of the lag only. -/
theorem ouStationary_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hBmeas : ∀ t, Measurable (B t))
    {γ D : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D) {X₀ : Ω → ℝ}
    (hX₀ : HasLaw X₀ (gaussianReal 0 (D / γ).toNNReal) P)
    (hIndep : IndepFun X₀ (fun ω t => B t ω) P) (s t : ℝ≥0)
    (F G : Lp ℝ 2 nonnegativeLebesgueMeasure)
    (hF : F =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ s)
    (hG : G =ᵐ[nonnegativeLebesgueMeasure] ouKernel γ t) :
    cov[fun ω => Real.exp (-(γ * s)) * X₀ ω + Real.sqrt (2 * D) * wienerIntegral hB F ω,
        fun ω => Real.exp (-(γ * t)) * X₀ ω + Real.sqrt (2 * D) * wienerIntegral hB G ω; P] =
      D / γ * Real.exp (-(γ * |(t : ℝ) - s|)) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hX₂ : MemLp X₀ 2 P := hX₀.memLp (memLp_id_gaussianReal' 2 (by simp))
  have hJ : ∀ H : Lp ℝ 2 nonnegativeLebesgueMeasure,
      MemLp (fun ω => Real.sqrt (2 * D) * wienerIntegral hB H ω) 2 P :=
    fun H => (Lp.memLp (wienerIntegral hB H)).const_mul (Real.sqrt (2 * D))
  have hXs : ∀ a : ℝ, MemLp (fun ω => a * X₀ ω) 2 P := fun a => hX₂.const_mul a
  have hzero : ∀ (a : ℝ) (H : Lp ℝ 2 nonnegativeLebesgueMeasure),
      cov[fun ω => a * X₀ ω, fun ω => Real.sqrt (2 * D) * wienerIntegral hB H ω; P] = 0 := by
    intro a H
    exact ((indepFun_wienerIntegral hB hBmeas hIndep H).comp (measurable_const_mul a)
      (measurable_const_mul _)).covariance_eq_zero (hXs a) (hJ H)
  have hvar : cov[X₀, X₀; P] = D / γ := by
    rw [covariance_self hX₀.aemeasurable, hX₀.variance_eq, variance_id_gaussianReal,
      Real.coe_toNNReal _ (div_nonneg hD hγ.le)]
  rw [show (fun ω => Real.exp (-(γ * s)) * X₀ ω + Real.sqrt (2 * D) * wienerIntegral hB F ω) =
      (fun ω => Real.exp (-(γ * s)) * X₀ ω) +
        (fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω) from rfl,
    show (fun ω => Real.exp (-(γ * t)) * X₀ ω + Real.sqrt (2 * D) * wienerIntegral hB G ω) =
      (fun ω => Real.exp (-(γ * t)) * X₀ ω) +
        (fun ω => Real.sqrt (2 * D) * wienerIntegral hB G ω) from rfl,
    covariance_add_left (hXs _) (hJ F) ((hXs _).add (hJ G)),
    covariance_add_right (hXs _) (hXs _) (hJ G), covariance_add_right (hJ F) (hXs _) (hJ G),
    hzero, covariance_comm (fun ω => Real.sqrt (2 * D) * wienerIntegral hB F ω), hzero,
    ouWiener_covariance hB hγ hD s t F G hF hG, covariance_const_mul_left,
    covariance_const_mul_right, hvar]
  have hexp : Real.exp (-(γ * s)) * Real.exp (-(γ * t)) = Real.exp (-(γ * ((s : ℝ) + t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]
  ring

end Stationary

end Coelestis.Nonequilibrium
