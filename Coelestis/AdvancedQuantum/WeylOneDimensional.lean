import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# QA-19 · One-dimensional Weyl lemma for `u'' = Q u`

**Theory.** Let `U ⊆ ℝ` be an open interval and `Q` continuous on `U`. A locally integrable
function `u` on `U` that solves `u'' = Q u` in the sense of distributions,
`∫ u φ'' = ∫ Q u φ` for every real `C^∞` function `φ` with compact support in `U`, agrees almost
everywhere on `U` with a classical solution: a function `v`, `C²` on `U`, with `v'' = Q v` at
every point of `U`. This is the regularity step owed by `AdvancedQuantum.LandauTorusRegularity`
for weak eigenfunctions: there the `y`-Fourier coefficients of a Landau state solve a Weber
equation `c_k'' = Q_k c_k`, and this lemma upgrades a distributional coefficient solution to a
classical one.

**Setting and assumptions.** `U` open and order-connected (open intervals, open rays and `ℝ`);
`Q : ℝ → ℂ` continuous on `U`; `u : ℝ → ℂ` locally integrable on `U` (in particular any
`L²_loc` function); the weak equation is tested against real test functions only (complex test
functions follow by linearity). Nothing is assumed about `u` outside `U`.

**Proof.** With `f = Q u ∈ L¹_loc(U)` put `F(x) = ∫_{x₀}^x f` (continuous) and
`G(x) = ∫_{x₀}^x F` (`C¹`, `G' = F`). Integration by parts and a Fubini step
(`∫_c^d p'(x) ∫_c^x f = −∫_c^d p f`) give `∫ G φ'' = ∫ f φ`, so `u − G` has vanishing
distributional second derivative. Two du Bois-Reymond steps (test functions of integral zero
are derivatives of test functions; Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`)
make `u − G` affine a.e., so `u = v := G + α + β x` a.e. Then `f = Q v` a.e. with `Q v`
continuous, so `F` is `C¹` with `F' = Q v`, and `v'' = Q v` on `U`.

**Not covered.** Higher dimensions (elliptic regularity), first-order terms, non-continuous `Q`.
The application to the torus Landau count is `AdvancedQuantum.LandauTorusWeakCoefficient`.

Catalogue: QA-19 (unnumbered prerequisite of the weak torus count).
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ContDiff Topology Interval

namespace Coelestis.AdvancedQuantum

section Weyl

variable {U : Set ℝ}

/-- A compact subset of an open order-connected set and a base point lie in an open interval
whose closure is contained in the set. -/
private lemma wl_box (hU : IsOpen U) (hconn : U.OrdConnected) {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ⊆ U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    ∃ c d : ℝ, c < x₀ ∧ x₀ < d ∧ Icc c d ⊆ U ∧ K ⊆ Ioo c d := by
  have hK' : IsCompact (insert x₀ K) := hK.insert x₀
  have hK'U : insert x₀ K ⊆ U := insert_subset hx₀ hKU
  obtain ⟨r₀, hr0, hrU⟩ := hK'.exists_cthickening_subset_open hU hK'U
  have hne : (insert x₀ K).Nonempty := ⟨x₀, mem_insert _ _⟩
  set lo := sInf (insert x₀ K)
  set hi := sSup (insert x₀ K)
  have hlo : lo ∈ insert x₀ K := hK'.sInf_mem hne
  have hhi : hi ∈ insert x₀ K := hK'.sSup_mem hne
  have hle : ∀ y ∈ insert x₀ K, lo ≤ y ∧ y ≤ hi := fun y hy =>
    ⟨csInf_le hK'.bddBelow hy, le_csSup hK'.bddAbove hy⟩
  have hc : lo - r₀ ∈ U := hrU (Metric.mem_cthickening_of_dist_le _ lo r₀ _ hlo
    (by rw [Real.dist_eq, show lo - r₀ - lo = -r₀ by ring, abs_neg, abs_of_pos hr0]))
  have hd : hi + r₀ ∈ U := hrU (Metric.mem_cthickening_of_dist_le _ hi r₀ _ hhi
    (by rw [Real.dist_eq, show hi + r₀ - hi = r₀ by ring, abs_of_pos hr0]))
  obtain ⟨h1, h2⟩ := hle x₀ (mem_insert _ _)
  refine ⟨lo - r₀, hi + r₀, by linarith, by linarith, hconn.out hc hd, fun y hy => ?_⟩
  obtain ⟨h3, h4⟩ := hle y (mem_insert_of_mem _ hy)
  exact ⟨by linarith, by linarith⟩

private lemma wl_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {c d : ℝ} (hcd : c ≤ d) (hg : ∀ x, x ∉ Ioc c d → g x = 0) :
    ∫ x, g x = ∫ x in c..d, g x := by
  rw [intervalIntegral.integral_of_le hcd, setIntegral_eq_integral_of_forall_compl_eq_zero hg]

private lemma wl_zero {E : Type*} [Zero E] {φ : ℝ → E} {S : Set ℝ} (h : tsupport φ ⊆ S)
    {x : ℝ} (hx : x ∉ S) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hx' => hx (h hx')

private lemma wl_integrable {u g : ℝ → ℂ} (hu : LocallyIntegrableOn u U) (hg : Continuous g)
    {c d : ℝ} (hsub : Icc c d ⊆ U) (hgz : ∀ x, x ∉ Icc c d → g x = 0) :
    Integrable (fun x => g x * u x) := by
  have h1 : IntegrableOn (fun x => g x * u x) (Icc c d) :=
    IntegrableOn.continuousOn_mul hg.continuousOn
      (hu.integrableOn_compact_subset hsub isCompact_Icc) isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra hxs
  exact (Function.mem_support.1 hx) (by rw [hgz x hxs, zero_mul])

private lemma wl_test_integrable (hU : IsOpen U) (hconn : U.OrdConnected) {x₀ : ℝ}
    (hx₀ : x₀ ∈ U) {u : ℝ → ℂ} (hu : LocallyIntegrableOn u U) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    Integrable (fun x => (φ x : ℂ) * u x) := by
  obtain ⟨c, d, -, -, hsub, hK⟩ := wl_box hU hconn hφc hφU hx₀
  refine wl_integrable hu (Complex.continuous_ofReal.comp hφ) hsub fun x hx => ?_
  rw [wl_zero hK (fun h => hx (Ioo_subset_Icc_self h)), Complex.ofReal_zero]

/-- **Fubini step.** `∫_c^d p' (x) ∫_c^x f = −∫_c^d p f` for integrable `f` and `p(d) = 0`. -/
private lemma wl_fubini {c d : ℝ} (hcd : c ≤ d) {f p p' : ℝ → ℂ} (hf : IntegrableOn f (Ioc c d))
    (hp : ∀ x, HasDerivAt p (p' x) x) (hp' : Continuous p') (hpd : p d = 0) :
    ∫ x in c..d, p' x * ∫ t in c..x, f t = -∫ t in c..d, p t * f t := by
  set μ := volume.restrict (Ioc c d)
  have hp'i : Integrable p' μ :=
    (hp'.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hprod : Integrable (fun z : ℝ × ℝ => p' z.1 * f z.2) (μ.prod μ) := hp'i.mul_prod hf
  set H : ℝ → ℝ → ℂ := fun x t => if t ≤ x then p' x * f t else 0 with hH
  have hS : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hHi : Integrable (Function.uncurry H) (μ.prod μ) := by
    have := hprod.indicator hS
    convert this using 1
    funext z
    simp [hH, Set.indicator_apply, Function.uncurry]
  have hswap := integral_integral_swap hHi
  have hin1 : ∀ x ∈ Ioc c d, ∫ t, H x t ∂μ = p' x * ∫ t in c..x, f t := by
    intro x hx
    have : (fun t => H x t) = (Iic x).indicator (fun t => p' x * f t) := by
      funext t; simp [hH, Set.indicator_apply]
    have hset : Ioc c d ∩ Iic x = Ioc c x := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hx.2⟩, h3⟩
    rw [this, setIntegral_indicator measurableSet_Iic, integral_const_mul, hset,
      intervalIntegral.integral_of_le hx.1.le]
  have hin2 : ∀ t ∈ Ioc c d, ∫ x, H x t ∂μ = -(p t * f t) := by
    intro t ht
    have : (fun x => H x t) = (Ici t).indicator (fun x => p' x * f t) := by
      funext x; simp [hH, Set.indicator_apply]
    rw [this, setIntegral_indicator measurableSet_Ici, integral_mul_const]
    have hset : Ioc c d ∩ Ici t = Icc t d := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]; constructor
      · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨ht.1.trans_le h1, h2⟩, h1⟩
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
        (hp'.intervalIntegrable _ _), hpd]
    ring
  calc ∫ x in c..d, p' x * ∫ t in c..x, f t = ∫ x, ∫ t, H x t ∂μ ∂μ := by
        rw [intervalIntegral.integral_of_le hcd]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx => (hin1 x hx).symm
    _ = ∫ t, ∫ x, H x t ∂μ ∂μ := hswap
    _ = ∫ t in Ioc c d, -(p t * f t) := setIntegral_congr_fun measurableSet_Ioc hin2
    _ = -∫ t in c..d, p t * f t := by rw [integral_neg, intervalIntegral.integral_of_le hcd]

/-- A smooth compactly supported function with integral zero is the derivative of a test
function supported in the same order-connected open set. -/
private lemma wl_antideriv (hU : IsOpen U) (hconn : U.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (h0 : ∫ x, χ x = 0) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ U ∧ deriv Φ = χ := by
  obtain ⟨c, d, hc, hd, hsub, hK⟩ := wl_box hU hconn hχc hχU hx₀
  have hcd : c < d := hc.trans hd
  set Φ : ℝ → ℝ := fun x => ∫ t in c..x, χ t with hΦ
  have hder : ∀ x, HasDerivAt Φ (χ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hχ.continuous.intervalIntegrable _ _)
      (hχ.continuous.stronglyMeasurableAtFilter _ _) hχ.continuous.continuousAt
  have hdΦ : deriv Φ = χ := funext fun x => (hder x).deriv
  have hz : ∀ x, x ∉ Icc c d → Φ x = 0 := by
    intro x hx
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · have : ∫ t in c..x, χ t = ∫ t in c..x, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_ge h.le] at ht
          exact wl_zero hK fun h' => by linarith [h'.1, ht.2]
      simp only [hΦ, this, intervalIntegral.integral_zero]
    · show ∫ t in c..x, χ t = 0
      rw [← wl_integral_eq (hc.trans hd |>.le.trans h.le) fun t ht => wl_zero hK fun h' =>
        ht ⟨h'.1, h'.2.le.trans h.le⟩, h0]
  refine ⟨Φ, ?_, HasCompactSupport.intro isCompact_Icc hz, ?_, hdΦ⟩
  · rw [contDiff_infty_iff_deriv, hdΦ]
    exact ⟨fun x => (hder x).differentiableAt, hχ⟩
  · refine (closure_minimal (fun x hx => ?_) isClosed_Icc).trans hsub
    by_contra h
    exact hx (hz x h)

private lemma wl_bump (hU : IsOpen U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ ∫ x, ψ x = 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let b : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  exact (Metric.closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hball

private lemma wl_combo {φ ψ : ℝ → ℝ} (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ)
    (hφU : tsupport φ ⊆ U) (hψU : tsupport ψ ⊆ U) (a : ℝ) :
    HasCompactSupport (fun x => φ x - a * ψ x) ∧ tsupport (fun x => φ x - a * ψ x) ⊆ U := by
  have hz : ∀ x, x ∉ tsupport φ ∪ tsupport ψ → φ x - a * ψ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr h)]
    ring
  refine ⟨HasCompactSupport.intro (hφc.isCompact.union hψc.isCompact) hz, ?_⟩
  refine (closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
    (union_subset hφU hψU)
  by_contra h
  exact hx (hz x h)

/-- **du Bois-Reymond, first order.** -/
private lemma wl_first (hU : IsOpen U) (hconn : U.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {g : ℝ → ℂ} (hg : LocallyIntegrableOn g U)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ((deriv φ x : ℝ) : ℂ) * g x = 0) :
    ∃ C : ℂ, ∀ᵐ x, x ∈ U → g x = C := by
  obtain ⟨ψ, hψ, hψc, hψU, hψ1⟩ := wl_bump hU hx₀
  set C := ∫ x, (ψ x : ℂ) * g x with hCdef
  refine ⟨C, ?_⟩
  have hloc : LocallyIntegrableOn (fun x => g x - C) U :=
    hg.sub (continuousOn_const.locallyIntegrableOn hU.measurableSet)
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [key] with x hx hxU
    exact sub_eq_zero.1 (hx hxU)
  intro φ hφ hφc hφU
  set a : ℝ := ∫ x, φ x with ha
  obtain ⟨hχc, hχU⟩ := wl_combo hφc hψc hφU hψU a
  have hφi1 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hψi1 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hχ0 : ∫ x, (φ x - a * ψ x) = 0 := by
    rw [integral_sub hφi1 (hψi1.const_mul a), integral_const_mul, hψ1]; ring
  obtain ⟨Φ, hΦ, hΦc, hΦU, hdΦ⟩ :=
    wl_antideriv hU hconn hx₀ (hφ.sub (contDiff_const.mul hψ)) hχc hχU hχ0
  have h1 := h Φ hΦ hΦc hΦU
  rw [hdΦ] at h1
  have hφi := wl_test_integrable hU hconn hx₀ hg hφ.continuous hφc hφU
  have hψi := wl_test_integrable hU hconn hx₀ hg hψ.continuous hψc hψU
  have e1 : ∫ x, ((φ x - a * ψ x : ℝ) : ℂ) * g x = (∫ x, (φ x : ℂ) * g x) - (a : ℂ) * C := by
    rw [hCdef, ← integral_const_mul, ← integral_sub hφi (hψi.const_mul _)]
    congr 1; funext x; push_cast; ring
  have hφC := wl_test_integrable hU hconn hx₀
    (continuousOn_const.locallyIntegrableOn hU.measurableSet : LocallyIntegrableOn
      (fun _ : ℝ => C) U) hφ.continuous hφc hφU
  simp_rw [Complex.real_smul]
  rw [show (fun x => (φ x : ℂ) * (g x - C)) = fun x => (φ x : ℂ) * g x - (φ x : ℂ) * C by
    funext x; ring]
  rw [integral_sub hφi hφC, integral_mul_const, integral_complex_ofReal]
  rw [e1] at h1
  linear_combination h1

/-- `∫ φ'(x) x dx = −∫ φ` for a test function. -/
private lemma wl_moment (hU : IsOpen U) (hconn : U.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x, ((deriv φ x : ℝ) : ℂ) * (x : ℂ) = -((∫ x, φ x : ℝ) : ℂ) := by
  obtain ⟨c, d, hc, hd, -, hK⟩ := wl_box hU hconn hφc hφU hx₀
  have hcd : c ≤ d := (hc.trans hd).le
  have hdK := (tsupport_deriv_subset (f := φ)).trans hK
  have hφ' := (contDiff_infty_iff_deriv.1 hφ)
  have hout : ∀ {g : ℝ → ℝ}, tsupport g ⊆ Ioo c d → ∀ x, x ∉ Ioc c d → g x = 0 :=
    fun hg x hx => wl_zero hg fun h => hx (Ioo_subset_Ioc_self h)
  rw [wl_integral_eq hcd fun x hx => by rw [hout hdK x hx, Complex.ofReal_zero, zero_mul],
    ← integral_complex_ofReal, wl_integral_eq hcd fun x hx => by
      rw [hout hK x hx, Complex.ofReal_zero] ]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := d)
    (u := fun x : ℝ => (x : ℂ)) (u' := fun _ => (1 : ℂ))
    (v := fun x => (φ x : ℂ)) (v' := fun x => ((deriv φ x : ℝ) : ℂ))
    (fun x _ => (hasDerivAt_id x).ofReal_comp)
    (fun x _ => (hφ'.1 x).hasDerivAt.ofReal_comp)
    intervalIntegrable_const
    ((Complex.continuous_ofReal.comp hφ'.2.continuous).intervalIntegrable _ _)
  have hφc0 : φ c = 0 := wl_zero hK fun h => lt_irrefl _ h.1
  have hφd0 : φ d = 0 := wl_zero hK fun h => lt_irrefl _ h.2
  simp only [hφc0, hφd0, Complex.ofReal_zero, mul_zero, sub_zero, one_mul, zero_sub] at hparts
  rw [← hparts]
  congr 1; funext x; ring

/-- **du Bois-Reymond, second order.** -/
private lemma wl_second (hU : IsOpen U) (hconn : U.OrdConnected) {x₀ : ℝ} (hx₀ : x₀ ∈ U)
    {g : ℝ → ℂ} (hg : LocallyIntegrableOn g U)
    (h : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) * g x = 0) :
    ∃ α β : ℂ, ∀ᵐ x, x ∈ U → g x = α + β * x := by
  obtain ⟨ψ, hψ, hψc, hψU, hψ1⟩ := wl_bump hU hx₀
  set γ := ∫ x, ((deriv ψ x : ℝ) : ℂ) * g x with hγdef
  have hlin : LocallyIntegrableOn (fun x : ℝ => γ * (x : ℂ)) U :=
    (continuous_const.mul Complex.continuous_ofReal).continuousOn.locallyIntegrableOn
      hU.measurableSet
  suffices hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ((deriv φ x : ℝ) : ℂ) * (g x + γ * x) = 0 by
    obtain ⟨C, hC⟩ := wl_first hU hconn hx₀ (g := fun x => g x + γ * x) (hg.add hlin) hw
    refine ⟨C, -γ, ?_⟩
    filter_upwards [hC] with x hx hxU
    have := hx hxU
    linear_combination this
  intro φ hφ hφc hφU
  set a : ℝ := ∫ x, φ x with ha
  obtain ⟨hχc, hχU⟩ := wl_combo hφc hψc hφU hψU a
  have hφi1 : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hψi1 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hχ0 : ∫ x, (φ x - a * ψ x) = 0 := by
    rw [integral_sub hφi1 (hψi1.const_mul a), integral_const_mul, hψ1]; ring
  obtain ⟨Φ, hΦ, hΦc, hΦU, hdΦ⟩ :=
    wl_antideriv hU hconn hx₀ (hφ.sub (contDiff_const.mul hψ)) hχc hχU hχ0
  have hφd := contDiff_infty_iff_deriv.1 hφ
  have hψd := contDiff_infty_iff_deriv.1 hψ
  have hdχ : deriv (fun x => φ x - a * ψ x) = fun x => deriv φ x - a * deriv ψ x :=
    funext fun x => (((hφd.1 x).hasDerivAt).sub (((hψd.1 x).hasDerivAt).const_mul a)).deriv
  have h1 := h Φ hΦ hΦc hΦU
  rw [hdΦ, hdχ] at h1
  have hφ'c : HasCompactSupport (deriv φ) := hφc.deriv
  have hψ'c : HasCompactSupport (deriv ψ) := hψc.deriv
  have hφ'U : tsupport (deriv φ) ⊆ U := tsupport_deriv_subset.trans hφU
  have hψ'U : tsupport (deriv ψ) ⊆ U := tsupport_deriv_subset.trans hψU
  have hφi := wl_test_integrable hU hconn hx₀ hg hφd.2.continuous hφ'c hφ'U
  have hψi := wl_test_integrable hU hconn hx₀ hg hψd.2.continuous hψ'c hψ'U
  have hφx := wl_test_integrable hU hconn hx₀ hlin hφd.2.continuous hφ'c hφ'U
  have e1 : ∫ x, ((deriv φ x - a * deriv ψ x : ℝ) : ℂ) * g x =
      (∫ x, ((deriv φ x : ℝ) : ℂ) * g x) - (a : ℂ) * γ := by
    rw [hγdef, ← integral_const_mul, ← integral_sub hφi (hψi.const_mul _)]
    congr 1; funext x; push_cast; ring
  rw [e1] at h1
  have hm := wl_moment hU hconn hx₀ hφ hφc hφU
  rw [show (fun x => ((deriv φ x : ℝ) : ℂ) * (g x + γ * x)) =
      fun x => ((deriv φ x : ℝ) : ℂ) * g x + ((deriv φ x : ℝ) : ℂ) * (γ * x) by funext x; ring,
    integral_add hφi hφx]
  rw [show (fun x => ((deriv φ x : ℝ) : ℂ) * (γ * x)) = fun x => γ * (((deriv φ x : ℝ) : ℂ) * x) by
    funext x; ring, integral_const_mul, hm]
  linear_combination h1

/-- Continuity of a primitive of a locally integrable function at points of `U`. -/
private lemma wl_primitive_cont (hU : IsOpen U) (hconn : U.OrdConnected) {x₀ : ℝ}
    (hx₀ : x₀ ∈ U) {f : ℝ → ℂ} (hf : LocallyIntegrableOn f U) {x : ℝ} (hx : x ∈ U) :
    ContinuousAt (fun y => ∫ t in x₀..y, f t) x := by
  obtain ⟨c, d, hc, hd, hsub, hK⟩ :=
    wl_box hU hconn isCompact_singleton (singleton_subset_iff.2 hx) hx₀
  have hcd : c ≤ d := (hc.trans hd).le
  have hxcd := hK (mem_singleton x)
  have hI : IntervalIntegrable f volume c d :=
    (hf.integrableOn_compact_subset (by rw [uIcc_of_le hcd]; exact hsub)
      isCompact_uIcc).intervalIntegrable
  have h := intervalIntegral.continuousOn_primitive_interval' hI
    (by rw [uIcc_of_le hcd]; exact ⟨hc.le, hd.le⟩)
  rw [uIcc_of_le hcd] at h
  exact h.continuousAt (Icc_mem_nhds hxcd.1 hxcd.2)

/-- Fundamental theorem of calculus at points of `U` for a function continuous on `U`. -/
private lemma wl_primitive_deriv (hU : IsOpen U) (hconn : U.OrdConnected) {x₀ : ℝ}
    (hx₀ : x₀ ∈ U) {f : ℝ → ℂ} (hf : ContinuousOn f U) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (fun y => ∫ t in x₀..y, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hconn.uIcc_subset hx₀ hx)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hU x hx) (hf.continuousAt (hU.mem_nhds hx))

end Weyl

/-- **One-dimensional Weyl lemma for `u'' = Q u`.** Let `U ⊆ ℝ` be an open interval (open and
order-connected; rays and `ℝ` included), `Q` continuous on `U`, and `u` locally integrable on
`U`. If `u` solves `u'' = Q u` in the sense of distributions on `U`, i.e.
`∫ u φ'' = ∫ Q u φ` for every real `C^∞` function `φ` with compact support in `U`, then `u`
agrees almost everywhere on `U` with a function `v` that is `C²` on `U` and solves
`v'' = Q v` classically at every point of `U`. -/
theorem weyl_second_order_ode {U : Set ℝ} (hU : IsOpen U) (hconn : U.OrdConnected)
    {Q u : ℝ → ℂ} (hQ : ContinuousOn Q U) (hu : LocallyIntegrableOn u U)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) * u x = ∫ x, (φ x : ℂ) * (Q x * u x)) :
    ∃ v : ℝ → ℂ, ContDiffOn ℝ 2 v U ∧ (∀ x ∈ U, deriv (deriv v) x = Q x * v x) ∧
      ∀ᵐ x, x ∈ U → u x = v x := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, contDiffOn_empty, fun x hx => hx.elim, ae_of_all _ fun x hx => hx.elim⟩
  set f : ℝ → ℂ := fun x => Q x * u x with hfdef
  have hf : LocallyIntegrableOn f U := (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun k hkU hk =>
    IntegrableOn.continuousOn_mul (hQ.mono hkU) (hu.integrableOn_compact_subset hkU hk) hk
  have hII : ∀ a ∈ U, ∀ b ∈ U, IntervalIntegrable f volume a b := fun a ha b hb =>
    (hf.integrableOn_compact_subset (hconn.uIcc_subset ha hb) isCompact_uIcc).intervalIntegrable
  set F : ℝ → ℂ := fun x => ∫ t in x₀..x, f t with hFdef
  have hFc : ContinuousOn F U := fun x hx =>
    (wl_primitive_cont hU hconn hx₀ hf hx).continuousWithinAt
  set G : ℝ → ℂ := fun x => ∫ t in x₀..x, F t with hGdef
  have hG : ∀ x ∈ U, HasDerivAt G (F x) x := fun x hx =>
    wl_primitive_deriv hU hconn hx₀ hFc hx
  have hGc : ContinuousOn G U := fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hGloc : LocallyIntegrableOn G U := hGc.locallyIntegrableOn hU.measurableSet
  -- Step 1: `u − G` has vanishing distributional second derivative.
  have hstep : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) * (u x - G x) = 0 := by
    intro φ hφ hφc hφU
    obtain ⟨c, d, hc, hd, hsub, hK⟩ := wl_box hU hconn hφc hφU hx₀
    have hcd : c ≤ d := (hc.trans hd).le
    have hφd := contDiff_infty_iff_deriv.1 hφ
    have hφdd := contDiff_infty_iff_deriv.1 hφd.2
    have hK1 : tsupport (deriv φ) ⊆ Ioo c d := tsupport_deriv_subset.trans hK
    have hK2 : tsupport (deriv (deriv φ)) ⊆ Ioo c d := tsupport_deriv_subset.trans hK1
    have hc2 : HasCompactSupport (deriv (deriv φ)) := hφc.deriv.deriv
    have hU2 : tsupport (deriv (deriv φ)) ⊆ U := hK2.trans (Ioo_subset_Icc_self.trans hsub)
    have hi1 := wl_test_integrable hU hconn hx₀ hu hφdd.2.continuous hc2 hU2
    have hi2 := wl_test_integrable hU hconn hx₀ hGloc hφdd.2.continuous hc2 hU2
    rw [show (fun x => ((deriv (deriv φ) x : ℝ) : ℂ) * (u x - G x)) = fun x =>
        ((deriv (deriv φ) x : ℝ) : ℂ) * u x - ((deriv (deriv φ) x : ℝ) : ℂ) * G x by
      funext x; ring, integral_sub hi1 hi2, hweak φ hφ hφc hφU, sub_eq_zero]
    have hout : ∀ {g : ℝ → ℝ}, tsupport g ⊆ Ioo c d → ∀ x, x ∉ Ioc c d → g x = 0 :=
      fun hg x hx => wl_zero hg fun h => hx (Ioo_subset_Ioc_self h)
    rw [wl_integral_eq hcd fun x hx => by rw [hout hK x hx, Complex.ofReal_zero, zero_mul],
      wl_integral_eq hcd fun x hx => by rw [hout hK2 x hx, Complex.ofReal_zero, zero_mul] ]
    have hcU : c ∈ U := hsub ⟨le_rfl, hcd⟩
    have hFI : IntervalIntegrable F volume c d :=
      (hFc.mono (by rw [uIcc_of_le hcd]; exact hsub)).intervalIntegrable
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := d)
      (u := G) (u' := F) (v := fun x => ((deriv φ x : ℝ) : ℂ))
      (v' := fun x => ((deriv (deriv φ) x : ℝ) : ℂ))
      (fun x hx => hG x (hsub (by rwa [uIcc_of_le hcd] at hx)))
      (fun x _ => (hφdd.1 x).hasDerivAt.ofReal_comp) hFI
      ((Complex.continuous_ofReal.comp hφdd.2.continuous).intervalIntegrable _ _)
    have hd1c : deriv φ c = 0 := wl_zero hK1 fun h => lt_irrefl _ h.1
    have hd1d : deriv φ d = 0 := wl_zero hK1 fun h => lt_irrefl _ h.2
    have hφc0 : φ c = 0 := wl_zero hK fun h => lt_irrefl _ h.1
    have hφd0 : φ d = 0 := wl_zero hK fun h => lt_irrefl _ h.2
    simp only [hd1c, hd1d, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub] at hparts
    have hfI : IntegrableOn f (Icc c d) := hf.integrableOn_compact_subset hsub isCompact_Icc
    have hfub := wl_fubini hcd (hfI.mono_set Ioc_subset_Icc_self)
      (p := fun x => (φ x : ℂ)) (p' := fun x => ((deriv φ x : ℝ) : ℂ))
      (fun x => (hφd.1 x).hasDerivAt.ofReal_comp)
      (Complex.continuous_ofReal.comp hφd.2.continuous) (by simp only [hφd0, Complex.ofReal_zero])
    have hφ'int : ∫ x in c..d, ((deriv φ x : ℝ) : ℂ) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hφd.1 x).hasDerivAt.ofReal_comp)
        ((Complex.continuous_ofReal.comp hφd.2.continuous).intervalIntegrable _ _),
        hφc0, hφd0, sub_self]
    have hprimc : ContinuousOn (fun x => ∫ t in c..x, f t) (uIcc c d) :=
      intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le hcd]; exact hfI)
    have hint2 : IntervalIntegrable
        (fun x => ((deriv φ x : ℝ) : ℂ) * ∫ t in c..x, f t) volume c d :=
      ((Complex.continuous_ofReal.comp hφd.2.continuous).continuousOn.mul hprimc).intervalIntegrable
    have hcalc : ∫ x in c..d, F x * ((deriv φ x : ℝ) : ℂ) =
        -∫ x in c..d, (φ x : ℂ) * f x := by
      rw [intervalIntegral.integral_congr (g := fun x => F c * ((deriv φ x : ℝ) : ℂ) +
          ((deriv φ x : ℝ) : ℂ) * ∫ t in c..x, f t) fun x hx => by
        rw [uIcc_of_le hcd] at hx
        simp only [hFdef]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hII x₀ hx₀ c hcU)
          (hII c hcU x (hsub hx))]
        ring]
      have hint1 : IntervalIntegrable (fun x => F c * ((deriv φ x : ℝ) : ℂ)) volume c d :=
        ((Complex.continuous_ofReal.comp hφd.2.continuous).intervalIntegrable _ _).const_mul _
      rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hφ'int, mul_zero, zero_add, hfub]
    have hswap : ∫ x in c..d, ((deriv (deriv φ) x : ℝ) : ℂ) * G x =
        ∫ x in c..d, G x * ((deriv (deriv φ) x : ℝ) : ℂ) := by
      congr 1; funext x; ring
    rw [hswap, hparts, hcalc, neg_neg]
  -- Step 2: `u − G` is affine almost everywhere.
  obtain ⟨α, β, hαβ⟩ := wl_second hU hconn hx₀ (hu.sub hGloc) hstep
  set v : ℝ → ℂ := fun x => G x + α + β * x with hvdef
  have hae : ∀ᵐ x, x ∈ U → u x = v x := by
    filter_upwards [hαβ] with x hx hxU
    have := hx hxU
    simp only [hvdef, Pi.sub_apply] at this ⊢
    linear_combination this
  -- Step 3: bootstrap.
  have hid : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := fun x => by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hvd : ∀ x ∈ U, HasDerivAt v (F x + β) x := fun x hx =>
    (((hG x hx).add_const α).add ((hid x).const_mul β)).congr_deriv (by ring)
  have hvc : ContinuousOn v U := fun x hx => (hvd x hx).continuousAt.continuousWithinAt
  have hQv : ContinuousOn (fun x => Q x * v x) U := hQ.mul hvc
  have hF' : ∀ x ∈ U, F x = ∫ t in x₀..x, Q t * v t := fun x hx =>
    intervalIntegral.integral_congr_ae (by
      filter_upwards [hae] with t ht htI
      simp only [hfdef]
      rw [ht (hconn.uIcc_subset hx₀ hx (uIoc_subset_uIcc htI))])
  have hFd : ∀ x ∈ U, HasDerivAt F (Q x * v x) x := fun x hx =>
    (wl_primitive_deriv hU hconn hx₀ hQv hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) hF')
  have hvdd : ∀ x ∈ U, HasDerivAt (deriv v) (Q x * v x) x := fun x hx =>
    ((hFd x hx).add_const β).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => (hvd y hy).deriv)
  refine ⟨v, ?_, fun x hx => (hvdd x hx).deriv, hae⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
  refine (contDiffOn_succ_iff_deriv_of_isOpen hU).2
    ⟨fun x hx => (hvd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num]
  refine (contDiffOn_succ_iff_deriv_of_isOpen hU).2
    ⟨fun x hx => (hvdd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hQv.congr fun x hx => (hvdd x hx).deriv

end Coelestis.AdvancedQuantum
