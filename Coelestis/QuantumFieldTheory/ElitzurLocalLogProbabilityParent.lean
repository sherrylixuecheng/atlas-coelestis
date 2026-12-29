import Coelestis.QuantumFieldTheory.ElitzurRadialJointLimitParent

/-!
# QF-29 · Small local log-weight changes in Gibbs probability

A local transformation preserving the reference probability changes the
tilted law by a positive density ratio with unit mean. The Gibbs probability
of a large logarithmic change controls its total variation from one. This
criterion passes to local symmetry and Haar cancellation in weak limits
through asymptotically intertwining observations.
QF-29.36–39. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

open private integral_tilted_div from Coelestis.QuantumFieldTheory.ElitzurRadialUnboundedSourceParent

private theorem gibbs_rotation_ratio {Ω : Type*} [MeasurableSpace Ω]
    (base : Measure Ω) [IsProbabilityMeasure base] (L : Ω → ℝ) (T : Ω ≃ᵐ Ω)
    (hInv : MeasurePreserving T base base)
    (hW : Integrable (fun p => Real.exp (L p)) base) :
    let μ := base.tilted L
    let R := fun p => Real.exp (L (T.symm p) - L p)
    Integrable R μ ∧ (∫ p, R p ∂μ) = 1 ∧
      ∀ F : Ω → ℝ, (∫ p, F (T p) ∂μ) = ∫ p, R p * F p ∂μ := by
  let μ := base.tilted L
  let R := fun p => Real.exp (L (T.symm p) - L p)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hW
  have hR : Integrable R μ := by
    apply (integrable_tilted_iff hW R).mpr
    have hS := (MeasurePreserving.symm T hInv).integrable_comp_of_integrable hW
    refine hS.congr (Eventually.of_forall fun p => ?_)
    change Real.exp (L (T.symm p)) = Real.exp (L p) • R p
    rw [smul_eq_mul, show R p = Real.exp (L (T.symm p) - L p) from rfl, ← Real.exp_add]
    congr 1
    ring
  have hEq (F : Ω → ℝ) : (∫ p, F (T p) ∂μ) = ∫ p, R p * F p ∂μ := by
    change (∫ p, F (T p) ∂(base.tilted L)) = ∫ p, R p * F p ∂(base.tilted L)
    rw [integral_tilted_div, integral_tilted_div]
    congr 1
    calc
      _ = ∫ p, Real.exp (L (T.symm p)) * F p ∂base := by
        simpa only [MeasurableEquiv.symm_apply_apply] using
          hInv.integral_comp' (fun p => Real.exp (L (T.symm p)) * F p)
      _ = _ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun p => ?_
        change Real.exp (L (T.symm p)) * F p = Real.exp (L p) * (R p * F p)
        rw [← mul_assoc, show R p = Real.exp (L (T.symm p) - L p) from rfl, ← Real.exp_add]
        congr 2
        ring
  refine ⟨hR, ?_, hEq⟩
  simpa only [mul_one, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul] using (hEq fun _ => 1).symm

/-- Probability-small log-weight changes imply total-variation convergence.
The displayed L¹ density discrepancy bounds the expectation difference
uniformly over all bounded measurable probes on each finite space. -/
theorem gibbs_local_log_change_total_variation {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (base : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (base n)]
    (L : ∀ n, Ω n → ℝ) (T : ∀ n, Ω n ≃ᵐ Ω n)
    (hL : ∀ n, Measurable (L n))
    (hInv : ∀ n, MeasurePreserving (T n) (base n) (base n))
    (hWeight : ∀ n, Integrable (fun p => Real.exp (L n p)) (base n))
    (hProb : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => ((base n).tilted (L n)).real
        {p | ε ≤ |L n ((T n).symm p) - L n p|}) atTop (𝓝 0)) :
    let Δ := fun n => ∫ p, |Real.exp (L n ((T n).symm p) - L n p) - 1| ∂((base n).tilted (L n))
    Tendsto Δ atTop (𝓝 0) ∧
    ∀ n (F : Ω n → ℝ) (M : ℝ), 0 ≤ M → Measurable F → (∀ p, |F p| ≤ M) →
      |(∫ p, F (T n p) ∂((base n).tilted (L n))) -
        ∫ p, F p ∂((base n).tilted (L n))| ≤ M * Δ n := by
  let μ (n : ℕ) := (base n).tilted (L n)
  let δ (n : ℕ) (p : Ω n) := L n ((T n).symm p) - L n p
  let R (n : ℕ) (p : Ω n) := Real.exp (δ n p)
  let Δ (n : ℕ) := ∫ p, |R n p - 1| ∂μ n
  have hProbability (n : ℕ) : IsProbabilityMeasure (μ n) := isProbabilityMeasure_tilted (hWeight n)
  have hRatio (n : ℕ) := gibbs_rotation_ratio (base n) (L n) (T n) (hInv n) (hWeight n)
  have hNeg (n : ℕ) : Integrable (fun p => max (1 - R n p) 0) (μ n) := by
    let _ := hProbability n
    exact ((integrable_const (1 : ℝ)).sub (hRatio n).1).sup (integrable_const 0)
  have hAbs (n : ℕ) : Integrable (fun p => |R n p - 1|) (μ n) := by
    let _ := hProbability n
    exact ((hRatio n).1.sub (integrable_const 1)).abs
  have hFactor (n : ℕ) : Δ n = 2 * (∫ p, max (1 - R n p) 0 ∂μ n) := by
    let _ := hProbability n
    have hInt : Integrable (R n) (μ n) := (hRatio n).1
    have hSub : Integrable (fun p => R n p - 1) (μ n) := hInt.sub (integrable_const 1)
    have hMean : (∫ p, R n p ∂μ n) = 1 := (hRatio n).2.1
    have hPoint (p : Ω n) : |R n p - 1| = R n p - 1 + 2 * max (1 - R n p) 0 := by
      by_cases h : 1 ≤ R n p
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring
      · have h' := le_of_not_ge h
        rw [abs_of_nonpos (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
        ring
    dsimp only [Δ]
    simp_rw [hPoint]
    rw [integral_add hSub ((hNeg n).const_mul 2), integral_sub hInt (integrable_const _),
      integral_const_mul, hMean]
    simp
  have hBound (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
      Δ n ≤ 2 * (ε + (μ n).real {p | ε ≤ |δ n p|}) := by
    let _ := hProbability n
    let S : Set (Ω n) := {p | ε ≤ |δ n p|}
    have hδ : Measurable (δ n) := ((hL n).comp (T n).symm.measurable).sub (hL n)
    have hS : MeasurableSet S := measurableSet_le measurable_const hδ.abs
    have hPoint (p : Ω n) : max (1 - R n p) 0 ≤ ε + S.indicator (fun _ => (1 : ℝ)) p := by
      by_cases hm : p ∈ S
      · rw [indicator_of_mem hm]
        have hp : 0 < R n p := Real.exp_pos _
        exact max_le (by linarith) (by linarith)
      · rw [indicator_of_notMem hm, add_zero]
        have hSmall : |δ n p| < ε := lt_of_not_ge hm
        have hExp := Real.add_one_le_exp (δ n p)
        have hNeg' := neg_le_abs (δ n p)
        change δ n p + 1 ≤ R n p at hExp
        exact max_le (by linarith) hε.le
    rw [hFactor]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∫ p, (ε + S.indicator (fun _ => (1 : ℝ)) p) ∂μ n :=
        integral_mono (hNeg n) ((integrable_const _).add ((integrable_const _).indicator hS)) hPoint
      _ = _ := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),
          integral_indicator_const _ hS]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, mul_one, one_mul]
        rfl
  refine ⟨?_, ?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    have hh := Metric.tendsto_nhds.1 (hProb (ε / 4) (by positivity)) (ε / 4) (by positivity)
    filter_upwards [hh] with n hn
    have hΔnonneg : 0 ≤ Δ n := integral_nonneg (fun _ => abs_nonneg _)
    change dist (Δ n) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hΔnonneg]
    have h := hBound (ε / 4) (by positivity) n
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    exact h.trans_lt (by linarith)
  · intro n F M hM hF hFbound
    let _ := hProbability n
    have hFI : Integrable F (μ n) := Integrable.of_bound hF.aestronglyMeasurable M
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hFbound p)
    have hProd : Integrable (fun p => R n p * F p) (μ n) := by
      refine ((hRatio n).1.const_mul M).mono'
        ((hRatio n).1.aestronglyMeasurable.mul hF.aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      change |R n p * F p| ≤ M * R n p
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hFbound p) (Real.exp_pos _).le
    rw [(hRatio n).2.2 F, ← integral_sub hProd hFI]
    change _ ≤ M * Δ n
    calc
      _ ≤ ∫ p, |R n p * F p - F p| ∂μ n := abs_integral_le_integral_abs
      _ ≤ ∫ p, M * |R n p - 1| ∂μ n := by
        refine integral_mono (hProd.sub hFI).abs ((hAbs n).const_mul M) fun p => ?_
        rw [show R n p * F p - F p = (R n p - 1) * F p by ring, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hFbound p) (abs_nonneg _)
      _ = _ := integral_const_mul _ _

/-- Probability-small local log-weight changes pass to every weak limit
through asymptotically intertwined measure-determining observations.
The configuration space may be noncompact. -/
theorem gibbs_log_probability_weak_limit_invariant
    {G X : Type*} [MeasurableSpace G] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (haar : Measure G) [IsProbabilityMeasure haar]
    (base : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (base n)]
    (L : ∀ n, Ω n → ℝ) (T : G → ∀ n, Ω n ≃ᵐ Ω n)
    (hL : ∀ n, Measurable (L n))
    (hWeight : ∀ n, Integrable (fun p => Real.exp (L n p)) (base n))
    (hInv : ∀ b n, MeasurePreserving (T b n) (base n) (base n))
    (hProb : ∀ b (ε : ℝ), 0 < ε →
      Tendsto (fun n => ((base n).tilted (L n)).real
        {p | ε ≤ |L n ((T b n).symm p) - L n p|}) atTop (𝓝 0))
    (embed : ∀ n, Ω n → X) (hEmbed : ∀ n, Measurable (embed n))
    (act : G → X → X) (hCont : ∀ b, Continuous (act b))
    (hAct : Measurable (fun z : G × X => act z.1 z.2))
    (test : (X →ᵇ ℝ) → Prop)
    (hDetermine : ∀ (σ τ : ProbabilityMeasure X),
      (∀ F : X →ᵇ ℝ, test F →
        (∫ p, F p ∂(σ : Measure X)) = ∫ p, F p ∂(τ : Measure X)) → σ = τ)
    (hIntertwine : ∀ b (F : X →ᵇ ℝ), test F →
      Tendsto (fun n => ∫ p, |F (embed n (T b n p)) - F (act b (embed n p))|
        ∂((base n).tilted (L n))) atTop (𝓝 0))
    (states : ℕ → ProbabilityMeasure X)
    (hStates : ∀ n, (states n : Measure X) = ((base n).tilted (L n)).map (embed n))
    (ω : ProbabilityMeasure X) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hWeak : Tendsto (states ∘ φ) atTop (𝓝 ω)) :
    (∀ b, MeasurePreserving (act b) (ω : Measure X) (ω : Measure X)) ∧
    ∀ (F : X → ℝ), Integrable F (ω : Measure X) →
      (∀ᵐ p ∂(ω : Measure X), (∫ b, F (act b p) ∂haar) = 0) →
      (∫ p, F p ∂(ω : Measure X)) = 0 := by
  let μ := (ω : Measure X)
  let ν n := (base n).tilted (L n)
  have hInvariant (b : G) : MeasurePreserving (act b) μ μ := by
    obtain ⟨hΔ, hTV⟩ := gibbs_local_log_change_total_variation
      base L (T b) hL (hInv b) hWeight (hProb b)
    refine ⟨(hCont b).measurable, ?_⟩
    have hEq : ω.map (act b) = ω := by
      apply hDetermine
      intro F hF
      let Fb := F.compContinuous (⟨act b, hCont b⟩ : C(X, X))
      let A := fun n => ∫ p, Fb p ∂(states n : Measure X)
      let B := fun n => ∫ p, F p ∂(states n : Measure X)
      let err := fun n => ∫ p, |F (embed n (T b n p)) - F (act b (embed n p))| ∂ν n
      let Δ := fun n => ∫ p, |Real.exp (L n ((T b n).symm p) - L n p) - 1| ∂ν n
      have hErr : Tendsto err atTop (𝓝 0) := hIntertwine b F hF
      have hBound (n : ℕ) : |A n - B n| ≤ err n + ‖F‖ * Δ n := by
        let _ : IsProbabilityMeasure (ν n) := isProbabilityMeasure_tilted (hWeight n)
        have hEmb : Measurable (fun p => F (embed n p)) := F.continuous.measurable.comp (hEmbed n)
        have hFi : Integrable (fun p => F (embed n (T b n p))) (ν n) :=
          Integrable.of_bound (hEmb.comp (T b n).measurable).aestronglyMeasurable ‖F‖
            (Eventually.of_forall fun p => F.norm_coe_le_norm (embed n (T b n p)))
        have hBi : Integrable (fun p => F (act b (embed n p))) (ν n) :=
          Integrable.of_bound
            (F.continuous.measurable.comp ((hCont b).measurable.comp (hEmbed n))).aestronglyMeasurable
            ‖F‖ (Eventually.of_forall fun p => F.norm_coe_le_norm (act b (embed n p)))
        let mid := ∫ p, F (embed n (T b n p)) ∂ν n
        have hAn : A n = ∫ p, F (act b (embed n p)) ∂ν n := by
          dsimp only [A]
          rw [hStates, integral_map (hEmbed n).aemeasurable Fb.continuous.aestronglyMeasurable]
          rfl
        have hBn : B n = ∫ p, F (embed n p) ∂ν n := by
          dsimp only [B]
          rw [hStates, integral_map (hEmbed n).aemeasurable F.continuous.aestronglyMeasurable]
        have h1 : |A n - mid| ≤ err n := by
          rw [abs_sub_comm, hAn]
          change |(∫ p, F (embed n (T b n p)) ∂ν n) - ∫ p, F (act b (embed n p)) ∂ν n| ≤ _
          rw [← integral_sub hFi hBi]
          exact abs_integral_le_integral_abs
        have h2 : |mid - B n| ≤ ‖F‖ * Δ n := by
          rw [hBn]
          exact hTV n (fun p => F (embed n p)) ‖F‖ (norm_nonneg _) hEmb
            (fun p => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (embed n p))
        exact (abs_sub_le (A n) mid (B n)).trans (add_le_add h1 h2)
      have hSmall : Tendsto (fun n => A n - B n) atTop (𝓝 0) := by
        have hRhs := hErr.add (hΔ.const_mul ‖F‖)
        apply squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hBound n)
        simpa only [mul_zero, add_zero] using hRhs
      have hFweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak F
      have hFbweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak Fb
      have hDiff : (∫ p, Fb p ∂μ) - (∫ p, F p ∂μ) = 0 := by
        exact tendsto_nhds_unique (hFbweak.sub hFweak) (hSmall.comp hφ.tendsto_atTop)
      change (∫ p, F p ∂μ.map (act b)) = ∫ p, F p ∂μ
      rw [integral_map (hCont b).measurable.aemeasurable F.continuous.aestronglyMeasurable]
      exact sub_eq_zero.mp hDiff
    exact congrArg (fun t : ProbabilityMeasure X => (t : Measure X)) hEq
  refine ⟨hInvariant, ?_⟩
  intro F hF hCentered
  let R : G × X → X := fun z => act z.1 z.2
  have hSkew : MeasurePreserving (fun z : G × X => (z.1, R z))
      (haar.prod μ) (haar.prod μ) :=
    (MeasurePreserving.id haar).skew_product hAct (Eventually.of_forall fun b => (hInvariant b).map_eq)
  have hR : MeasurePreserving R (haar.prod μ) μ :=
    (measurePreserving_snd (μ := haar) (ν := μ)).comp hSkew
  have hRF : Integrable F ((haar.prod μ).map R) := by rwa [hR.map_eq]
  calc
    _ = ∫ z, F (R z) ∂haar.prod μ := by
      rw [← integral_map hR.measurable.aemeasurable hRF.aestronglyMeasurable, hR.map_eq]
    _ = ∫ p, ∫ b, F (act b p) ∂haar ∂μ :=
      integral_prod_symm _ (hR.integrable_comp_of_integrable hF)
    _ = 0 := integral_eq_zero_of_ae hCentered

/-- The logarithmic weight in the unbounded radial site-source Gibbs law. -/
noncomputable def radialHiggsSiteSourceLog {g : GaugeGroup} {l : ℕ+} (P : g.image →ᵇ ℝ)
    (β h κ lam : ℝ) (p : RadialHiggsVolume g l) : ℝ :=
  -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p

open private siteSource_measurable from Coelestis.QuantumFieldTheory.ElitzurRadialUnboundedSourceParent
open private radialHiggsLocalTransform_measurable from
  Coelestis.QuantumFieldTheory.ElitzurRadialEmbedding

private theorem radialSiteSourceLog_measurable {g : GaugeGroup} {l : ℕ+}
    (P : g.image →ᵇ ℝ) (β h κ lam : ℝ) :
    Measurable (radialHiggsSiteSourceLog (l := l) P β h κ lam) :=
  ((((YangMills.Controls.wilsonEnergy_measurable g l).comp measurable_fst).const_mul (-β)).add
    (measurable_radialHiggsAction κ lam)).add ((siteSource_measurable P).const_mul h)

private theorem radialSiteSourceLog_local_variation {g : GaugeGroup} {l : ℕ+}
    (P : g.image →ᵇ ℝ) (β h κ lam : ℝ) (v : Site l) (b : g.image) (p : RadialHiggsVolume g l) :
    let logW := radialHiggsSiteSourceLog (l := l) P β h κ lam
    |logW (higgsLocalTransform v b p) - logW p| ≤ (2 * |h| * ‖P‖) * |radius (p.2 v)| := by
  let logW := radialHiggsSiteSourceLog (l := l) P β h κ lam
  let T := higgsLocalTransform (g := g) (X := RadialHiggsValue g) v
  let d := 2 * |h| * ‖P‖
  have hRadius (b : g.image) (p : RadialHiggsVolume g l) (x : Site l) :
      radius ((T b p).2 x) = radius (p.2 x) :=
    smul_radius (wilsonLocalRotation v b x) (p.2 x)
  have hVariation (b : g.image) (p : RadialHiggsVolume g l) :
      |logW (T b p) - logW p| ≤ d * |radius (p.2 v)| := by
    have hLink : (T b p).1 = wilsonLocalLinks v b p.1 := rfl
    have hSum :
        radialHiggsSiteSource P (T b p) - radialHiggsSiteSource P p =
          radius (p.2 v) * (P (angular ((T b p).2 v)) - P (angular (p.2 v))) := by
      unfold radialHiggsSiteSource
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
      · rw [hRadius]
        ring
      · intro x _ hx
        have hOff : (T b p).2 x = p.2 x := by
          change wilsonLocalRotation v b x • p.2 x = _
          simp [wilsonLocalRotation, hx]
        rw [hOff, sub_self]
      · exact fun hv => (hv (Finset.mem_univ v)).elim
    have hProbe (q : RadialHiggsValue g) : |P (angular q)| ≤ ‖P‖ := by
      simpa only [Real.norm_eq_abs] using P.norm_coe_le_norm (angular q)
    have hOsc : |P (angular ((T b p).2 v)) - P (angular (p.2 v))| ≤ 2 * ‖P‖ :=
      (abs_sub _ _).trans (by linarith only [hProbe ((T b p).2 v), hProbe (p.2 v)])
    change |-β * wilsonEnergy (T b p).1 + radialHiggsAction κ lam (T b p) +
      h * radialHiggsSiteSource P (T b p) -
      (-β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p)| ≤ _
    rw [hLink, wilson_local_energy, radial_higgs_action_invariant κ lam v b p]
    rw [show -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P (T b p) -
      (-β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p) =
      h * (radialHiggsSiteSource P (T b p) - radialHiggsSiteSource P p) by ring, hSum, abs_mul, abs_mul]
    calc
      _ ≤ |h| * (|radius (p.2 v)| * (2 * ‖P‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOsc (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by dsimp [d]; ring
  exact hVariation b p

/-- The extensive unbounded source meets the probability-small log-change
criterion for arbitrary chosen sites and local rotations. -/
theorem radial_higgs_site_source_log_change_in_probability {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (v : ∀ n, Site (L n)) (b : ℕ → g.image) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n =>
      let logW := radialHiggsSiteSourceLog (l := L n) P (β n) (h n) (κ n) (lam n)
      (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).real
        {p | ε ≤ |logW (higgsLocalTransform (v n) (b n) p) - logW p|})
      atTop (𝓝 0) := by
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (n : ℕ) : |h n| ≤ H :=
    (hH₀ (h n) ⟨n, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_site_source_uniform_first_moment ν τ P B H K U a ha
  let μ (n : ℕ) := radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)
  let S (n : ℕ) : Set (RadialHiggsVolume g (L n)) := {p |
    let logW := radialHiggsSiteSourceLog P (β n) (h n) (κ n) (lam n)
    ε ≤ |logW (higgsLocalTransform (v n) (b n) p) - logW p|}
  let d (n : ℕ) := 2 * |h n| * ‖P‖
  have hBound (n : ℕ) : (μ n).real (S n) ≤ d n * C / ε := by
    let logW := radialHiggsSiteSourceLog (l := L n) P (β n) (h n) (κ n) (lam n)
    let R := fun p : RadialHiggsVolume g (L n) => |radius (p.2 (v n))|
    have hT := radialHiggsLocalTransform_measurable (g := g) (v n) (b n)
    have hm : Measurable logW := radialSiteSourceLog_measurable P _ _ _ _
    have hS : MeasurableSet (S n) := measurableSet_le measurable_const ((hm.comp hT).sub hm).abs
    obtain ⟨hPr, hMom⟩ := hC (L n) (β n) (h n) (κ n) (lam n)
      (hBeta n) (hH n) (hKappa n) (hLam n).1 (hLam n).2
    let _ : IsProbabilityMeasure (μ n) := hPr
    have hPt (p : RadialHiggsVolume g (L n)) : (S n).indicator (fun _ => ε) p ≤ d n * R p := by
      by_cases hp : p ∈ S n
      · rw [indicator_of_mem hp]
        exact hp.trans (radialSiteSourceLog_local_variation P (β n) (h n) (κ n) (lam n) (v n) (b n) p)
      · rw [indicator_of_notMem hp]
        exact mul_nonneg (by dsimp [d]; positivity) (abs_nonneg _)
    have hInt : Integrable (fun p => d n * R p) (μ n) := ((hMom (v n)).1).const_mul _
    have hi := integral_mono ((integrable_const ε).indicator hS) hInt hPt
    rw [integral_indicator_const _ hS, integral_const_mul, smul_eq_mul] at hi
    exact (le_div_iff₀ hε).mpr (hi.trans (mul_le_mul_of_nonneg_left (hMom (v n)).2 (by
      dsimp [d]
      positivity)))
  have hSmall : Tendsto (fun n => d n * (C : ℝ) / ε) atTop (𝓝 0) := by
    simpa only [d, abs_zero, mul_zero, zero_mul, zero_div] using
      ((((hSource.abs.const_mul 2).mul_const ‖P‖).mul_const (C : ℝ)).div_const ε)
  change Tendsto (fun n => (μ n).real (S n)) atTop (𝓝 0)
  exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) hBound hSmall

private noncomputable def radialLocalEquiv {g : GaugeGroup} {l : ℕ+} (v : Site l) (b : g.image) :
    RadialHiggsVolume g l ≃ᵐ RadialHiggsVolume g l where
  toFun := higgsLocalTransform v b
  invFun := higgsLocalTransform v b⁻¹
  left_inv p := by
    change higgsLocalTransform v b⁻¹ (higgsLocalTransform v b p) = p
    rw [← higgs_local_mul, inv_mul_cancel]
    apply Prod.ext
    · funext e
      simp [higgsLocalTransform, wilsonLocalLinks, wilsonLocalRotation]
    · funext x
      simp [higgsLocalTransform, matterLocalRotation, wilsonLocalRotation]
  right_inv p := by
    change higgsLocalTransform v b (higgsLocalTransform v b⁻¹ p) = p
    rw [← higgs_local_mul, mul_inv_cancel]
    apply Prod.ext
    · funext e
      simp [higgsLocalTransform, wilsonLocalLinks, wilsonLocalRotation]
    · funext x
      simp [higgsLocalTransform, matterLocalRotation, wilsonLocalRotation]
  measurable_toFun := radialHiggsLocalTransform_measurable v b
  measurable_invFun := radialHiggsLocalTransform_measurable v b⁻¹

/-- Actual site-sourced radial Gibbs laws become locally invariant in total
variation as the source tends to zero, uniformly over bounded measurable
tests, with no restriction on the chosen sites, rotations or side lengths. -/
theorem radial_higgs_site_source_local_total_variation {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (v : ∀ n, Site (L n)) (b : ℕ → g.image) :
    let μ := fun n => radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)
    let Δ := fun n =>
      let logW := radialHiggsSiteSourceLog (l := L n) P (β n) (h n) (κ n) (lam n)
      ∫ p, |Real.exp (logW (higgsLocalTransform (v n) (b n)⁻¹ p) - logW p) - 1| ∂μ n
    Tendsto Δ atTop (𝓝 0) ∧
    ∀ n (F : RadialHiggsVolume g (L n) → ℝ) (M : ℝ), 0 ≤ M → Measurable F → (∀ p, |F p| ≤ M) →
      |(∫ p, F (higgsLocalTransform (v n) (b n) p) ∂μ n) - ∫ p, F p ∂μ n| ≤ M * Δ n := by
  let base (n : ℕ) := higgsMatterMeasure (l := L n) ν (radialHiggsMeasure ν τ)
  let logW (n : ℕ) := radialHiggsSiteSourceLog (l := L n) P (β n) (h n) (κ n) (lam n)
  let T (n : ℕ) := radialLocalEquiv (v n) (b n)
  let _ : ∀ n, IsProbabilityMeasure (base n) := fun n => inferInstanceAs
    (IsProbabilityMeasure (higgsMatterMeasure (l := L n) ν (radialHiggsMeasure ν τ)))
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (n : ℕ) : |h n| ≤ H :=
    (hH₀ (h n) ⟨n, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_site_source_uniform_first_moment ν τ P B H K U a ha
  have hW (n : ℕ) : Integrable (fun p => Real.exp (logW n p)) (base n) := by
    have hPr : IsProbabilityMeasure ((base n).tilted (logW n)) :=
      (hC (L n) (β n) (h n) (κ n) (lam n) (hBeta n) (hH n) (hKappa n) (hLam n).1 (hLam n).2).1
    by_contra hn
    let _ : IsProbabilityMeasure ((base n).tilted (logW n)) := hPr
    exact (IsProbabilityMeasure.neZero _).out (tilted_of_not_integrable hn)
  have hInv (n : ℕ) : MeasurePreserving (T n) (base n) (base n) := by
    change MeasurePreserving (higgsLocalTransform (g := g) (X := RadialHiggsValue g) (v n) (b n))
      (base n) (base n)
    exact higgs_local_measurePreserving (v n) ν (radialHiggsMeasure ν τ) (radialHiggs_measurePreserving ν τ) (b n)
  exact gibbs_local_log_change_total_variation base logW T
    (fun n => radialSiteSourceLog_measurable P (β n) (h n) (κ n) (lam n)) hInv hW
    (radial_higgs_site_source_log_change_in_probability ν τ P L β κ lam h hSource
      B K U a ha hBeta hKappa hLam v (fun n => (b n)⁻¹))

end Coelestis.QuantumFieldTheory
