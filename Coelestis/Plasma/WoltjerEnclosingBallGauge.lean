import Coelestis.Plasma.WoltjerWeakGauge
import Coelestis.Plasma.WoltjerLevelSetCurl

/-!
# PL-12 · Weak potentials by extension to an enclosing ball

A classical solenoidal tangent field extended by zero belongs to the
closed curl space of a ball containing the entire closed domain.
Curl-free dual tests on the ball can be mollified inside a smaller
ball containing the field. The local scalar primitive is then used
as a smooth ambient divergence test on the original domain.

An enclosing-ball weak curl inverse therefore supplies a weak potential
on the original domain without any cut or potential input. This serves
the potential-existence role in Faraco and Lindberg, Proposition 3.4
(arXiv:1806.09526), in the square-integrable weak class.

Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Metric Set Space
open scoped ContDiff RealInnerProductSpace Topology

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Field" => (Point → EuclideanSpace ℝ (Fin 3))

theorem woltjer_enclosing_ball_zero_extension_admissible (Ω : Set Point) (hΩ : IsOpen Ω)
    (hK : IsCompact (closure Ω)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hInside : Ω ⊆ ball (0 : Point) r)
    (B : Field) (hB : Continuous B)
    (hSol : ∀ u : Point → ℝ, ContDiff ℝ 1 u → (∫ x in Ω, ⟪Space.grad u x, B x⟫) = 0)
    (Bl : WoltjerDomainL2 (ball (0 : Point) R))
    (hBl : (Bl : Field) =ᵐ[volume.restrict (ball (0 : Point) R)] Ω.indicator B) :
    Bl ∈ woltjerDomainCurlSpace (ball (0 : Point) R) := by
  let E : Set Point := ball (0 : Point) R
  let m := (r + R) / 2
  let U : Set Point := ball (0 : Point) m
  have hm : 0 < m := by dsimp [m]; linarith
  have hrm : r < m := by dsimp [m]; linarith
  have hmR : m < R := by dsimp [m]; linarith
  have hR : 0 < R := hr.trans hrR
  have hE : IsOpen E := isOpen_ball
  have hEK : IsCompact (closure E) := by
    change IsCompact (closure (ball (0 : Point) R))
    rw [closure_ball _ hR.ne']
    exact isCompact_closedBall _ _
  have hSub : Ω ⊆ E := hInside.trans (ball_subset_ball hrR.le)
  refine (woltjer_domain_curl_space_iff_weak_curl_free_orthogonal E hEK Bl).mpr fun F hF => ?_
  let μ := (volume : Measure Point).restrict E
  letI : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure Point).restrict E) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hEK.measure_lt_top⟩
  let F₀ : Field := E.indicator (F : Field)
  let G : Field := Ω.indicator B
  have hIF : Integrable F₀ volume := (integrable_indicator_iff hE.measurableSet).mpr
    ((Lp.memLp F).integrable (by norm_num))
  have hIG : Integrable G volume := (integrable_indicator_iff hΩ.measurableSet).mpr
    ((hB.continuousOn.integrableOn_compact hK).mono_set subset_closure)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
  let C := max 0 M
  have hGB (x : Point) : ‖G x‖ ≤ C := by
    by_cases hx : x ∈ Ω
    · change ‖Ω.indicator B x‖ ≤ max 0 M
      rw [indicator_of_mem hx]
      exact (hM x (subset_closure hx)).trans (le_max_right 0 M)
    · simp [G, hx, C, le_max_left]
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let bump (n : ℕ) : ContDiffBump (0 : Point) :=
    ⟨ε n / 2, ε n, half_pos (hε n), half_lt_self (hε n)⟩
  have hBump : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hSmall : ∀ᶠ n in atTop, (bump n).rOut < R - m :=
    hBump.eventually (Iio_mem_nhds (sub_pos.mpr hmR))
  let η (n : ℕ) := (bump n).normed (volume : Measure Point)
  let Q (n : ℕ) (x : Point) := ∫ y in E, η n (x - y) • F y
  have hQ (n : ℕ) (x : Point) : Q n x = ∫ y, η n (x - y) • F₀ y := by
    change (∫ y in E, η n (x - y) • F y) = _
    rw [← integral_indicator hE.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      by_cases hy : y ∈ E <;> simp [F₀, hy])
  have hPair : ∀ᶠ n in atTop, (∫ x, ⟪G x, ∫ y, η n (x - y) • F₀ y⟫) = 0 := by
    filter_upwards [hSmall] with n hn
    have hInside' (x : Point) (hx : x ∈ U) : tsupport (fun y => η n (x - y)) ⊆ E := by
      have hSupp : Function.support (fun y => η n (x - y)) ⊆ closedBall x (bump n).rOut := by
        intro y hy
        have hy' : x - y ∈ ball (0 : Point) (bump n).rOut := by
          rw [← (bump n).support_normed_eq (μ := volume)]
          exact hy
        rw [mem_closedBall, dist_comm, _root_.dist_eq_norm]
        exact (mem_ball_zero_iff.mp hy').le
      intro y hy
      have hdy : dist y x ≤ (bump n).rOut := closure_minimal hSupp isClosed_closedBall hy
      have hdx : dist x 0 < m := hx
      exact show dist y 0 < R by linarith only [dist_triangle y x 0, hdy, hn, hdx]
    obtain ⟨hSmooth, hCurl⟩ := woltjer_weak_curl_free_mollification E hE.measurableSet hEK
      F hF (η n) (bump n).contDiff_normed (bump n).hasCompactSupport_normed
    obtain ⟨u, hu, huGrad⟩ := woltjer_convex_curl_free_gradient_on U isOpen_ball
      (convex_ball (0 : Point) m) (Q n) (hSmooth.of_le (by simp)).contDiffOn
      (fun x hx => hCurl x (hInside' x hx))
    obtain ⟨v, hv, hvGrad⟩ := woltjer_gradient_extend_ball hr hrm u hu
    simp_rw [← hQ]
    calc
      _ = ∫ x in Ω, ⟪B x, Q n x⟫ := by
        rw [← integral_indicator hΩ.measurableSet]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          by_cases hx : x ∈ Ω <;> simp [G, hx])
      _ = ∫ x in Ω, ⟪Space.grad v x, B x⟫ := by
        apply setIntegral_congr_fun hΩ.measurableSet
        intro x hx
        change ⟪B x, Q n x⟫ = ⟪Space.grad v x, B x⟫
        rw [hvGrad x (hInside hx), huGrad x (ball_subset_ball hrm.le (hInside hx))]
        exact real_inner_comm (Q n x) (B x)
      _ = 0 := hSol v hv
  have hRatio : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn :=
    Eventually.of_forall fun n => by change ε n ≤ 2 * (ε n / 2); linarith
  have hLimit := woltjer_tendsto_mollified_pairing F₀ G hIF hIG C (le_max_left _ _) hGB
    bump 2 hBump hRatio
  have hZero : Tendsto (fun n => ∫ x, ⟪G x, ∫ y, η n (x - y) • F₀ y⟫)
      atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' (hPair.mono fun _ h => h.symm)
  have hGlobal : (∫ x, ⟪G x, F₀ x⟫) = 0 := tendsto_nhds_unique hLimit hZero
  rw [L2.inner_def]
  calc
    _ = ∫ x in E, ⟪G x, F x⟫ :=
      integral_congr_ae (hBl.mono fun x hx =>
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) => ⟪z, F x⟫) hx)
    _ = ∫ x, ⟪G x, F₀ x⟫ := by
      rw [← integral_indicator hE.measurableSet]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        by_cases hx : x ∈ E <;> simp [F₀, hx])
    _ = 0 := hGlobal

theorem woltjer_regular_level_exists_weak_vector_potential (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (B : Field) (hB : ContDiff ℝ 1 B)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (Bl : WoltjerDomainL2 {x | 0 < ρ x}) (hRep : (Bl : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B) :
    ∃ A : WoltjerDomainL2 {x | 0 < ρ x}, WoltjerWeakVectorPotential {x | 0 < ρ x} A Bl := by
  let Ω : Set Point := {x | 0 < ρ x}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hρ.continuous
  obtain ⟨r, hr, hrBound⟩ := hK.isBounded.exists_pos_norm_lt
  let R := r + 1
  let E : Set Point := ball (0 : Point) R
  have hR : 0 < R := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hE : IsOpen E := isOpen_ball
  have hEK : IsCompact (closure E) := by
    change IsCompact (closure (ball (0 : Point) R))
    rw [closure_ball _ hR.ne']
    exact isCompact_closedBall _ _
  have hInside : Ω ⊆ ball (0 : Point) r := fun _ hx =>
    mem_ball_zero_iff.mpr (hrBound _ (subset_closure hx))
  have hSub : Ω ⊆ E := hInside.trans (ball_subset_ball hrR.le)
  have hB₂ : MemLp B 2 (volume.restrict Ω) := (Lp.memLp Bl).ae_eq hRep
  have hB₀₂ : MemLp (Ω.indicator B) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hB₂
  let hb := hB₀₂.mono_measure (Measure.restrict_le_self (s := E))
  let B₀ : WoltjerDomainL2 E := hb.toLp (Ω.indicator B)
  have hB₀ : (B₀ : Field) =ᵐ[volume.restrict E] Ω.indicator B := hb.coeFn_toLp
  have hMem : B₀ ∈ woltjerDomainCurlSpace E :=
    woltjer_enclosing_ball_zero_extension_admissible Ω hΩ hK hr hrR hInside B hB.continuous
      (fun u hu => woltjer_regular_level_solenoidal_gradient_pairing ρ B hρ hB hK hReg hTan hDiv u hu)
      B₀ hB₀
  obtain ⟨A₀, hA₀, _⟩ := woltjer_biotSavart_ordinary_weak_helicity E hE hEK ⟨B₀, hMem⟩
  have hle : volume.restrict Ω ≤ (volume : Measure Point).restrict E :=
    Measure.restrict_mono hSub le_rfl
  let ha := (Lp.memLp A₀).mono_measure hle
  let A : WoltjerDomainL2 Ω := ha.toLp (A₀ : Field)
  have hA : (A : Field) =ᵐ[volume.restrict Ω] (A₀ : Field) := ha.coeFn_toLp
  have hB₀in : (B₀ : Field) =ᵐ[volume.restrict Ω] B := by
    filter_upwards [hB₀.filter_mono (ae_mono hle), ae_restrict_mem hΩ.measurableSet] with x hx hy
    simpa [hy] using hx
  refine ⟨A, fun φ => ?_⟩
  let ψ : WoltjerDomainTest E := ⟨φ, φ.property.1, φ.property.2.trans hSub⟩
  have hLeft : (∫ x in E, ⟪A₀ x, Space.curl (φ : Field) x⟫) =
      ∫ x in Ω, ⟪A₀ x, Space.curl (φ : Field) x⟫ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hSub
    intro x hx
    have hz : Space.curl (φ : Field) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (woltjer_domain_test_curl_support φ ht))
    rw [hz, inner_zero_right]
  have hRight : (∫ x in E, ⟪B₀ x, (φ : Field) x⟫) = ∫ x in Ω, ⟪B₀ x, (φ : Field) x⟫ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hE.measurableSet hSub
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx.2 (φ.property.2 ht)), inner_zero_right]
  have hLaw := hA₀ ψ
  change (∫ x in E, ⟪A₀ x, Space.curl (φ : Field) x⟫) = ∫ x in E, ⟪B₀ x, (φ : Field) x⟫ at hLaw
  rw [hLeft, hRight] at hLaw
  calc
    _ = ∫ x in Ω, ⟪A₀ x, Space.curl (φ : Field) x⟫ :=
      integral_congr_ae (hA.mono fun x hx =>
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) => ⟪z, Space.curl (φ : Field) x⟫) hx)
    _ = ∫ x in Ω, ⟪B₀ x, (φ : Field) x⟫ := hLaw
    _ = _ := integral_congr_ae ((hB₀in.trans hRep.symm).mono fun x hx =>
      congrArg (fun z : EuclideanSpace ℝ (Fin 3) => ⟪z, (φ : Field) x⟫) hx)

/-- Gauge independence tests admissibility on any regular bounded level
domain. The weak potentials quantified here exist by the enclosing-ball
construction. -/
theorem woltjer_regular_level_admissible_iff_gauge_independent (ρ : Point → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hK : IsCompact (closure {x | 0 < ρ x}))
    (hReg : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → Space.grad ρ x ≠ 0)
    (B : Field) (hB : ContDiff ℝ 1 B)
    (hDiv : ∀ x, 0 < ρ x → Space.div B x = 0)
    (hTan : ∀ x ∈ closure {x | 0 < ρ x}, ρ x = 0 → ⟪Space.grad ρ x, B x⟫ = 0)
    (Bl : WoltjerDomainL2 {x | 0 < ρ x}) (hRep : (Bl : Field) =ᵐ[volume.restrict {x | 0 < ρ x}] B) :
    let Ω : Set Point := {x | 0 < ρ x}
    Bl ∈ woltjerDomainCurlSpace Ω ↔
      ∀ A P : WoltjerDomainL2 Ω, WoltjerWeakVectorPotential Ω A Bl →
        WoltjerWeakVectorPotential Ω P Bl → ⟪A, Bl⟫ = ⟪P, Bl⟫ := by
  obtain ⟨A₀, hA₀⟩ := woltjer_regular_level_exists_weak_vector_potential ρ hρ hK hReg B hB
    hDiv hTan Bl hRep
  let Ω : Set Point := {x | 0 < ρ x}
  change Bl ∈ woltjerDomainCurlSpace Ω ↔ _
  constructor
  · intro hMem A P hA hP
    have hh := (woltjer_weak_helicity_gauge_independent_iff Ω hK A Bl hA).mp hMem P hP
    exact hh.symm
  · intro h
    exact (woltjer_weak_helicity_gauge_independent_iff Ω hK A₀ Bl hA₀).mpr
      (fun P hP => (h A₀ P hA₀ hP).symm)

end Coelestis.Plasma
