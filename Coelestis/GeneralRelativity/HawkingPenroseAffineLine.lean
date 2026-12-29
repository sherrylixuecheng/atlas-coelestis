import Coelestis.GeneralRelativity.HawkingPenroseReturnCurves
import Coelestis.GeneralRelativity.HawkingPenroseChronologyFocusing
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.AvezSeifert

/-!
# GR-14 · Affine parametrization of an ambient maximizing causal line

Two fixed events in a convex normal neighborhood give a common affine
normalization of maximizing causal windows. Future causal geodesic
completeness and causality identify these windows with pieces of the
same injective maximal geodesic. Inextendibility at both ends makes
the clock surjective. The affine windows preserve ambient maximization,
and achronal windows specialize the argument to zero proper time.

Combined with first-exit gluing and the intrinsic focusing estimates, this
yields strong causality under chronology, future causal geodesic completeness,
causal Ricci convergence, and transverse curvature genericity. The implication
uses a metrizable sigma-compact manifold and has no global hyperbolicity premise.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Filter Manifold MeasureTheory
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

local notation "cones" => TimeOrientation.coneStructure o

/-- An ambient maximizing causal curve without endpoints is a complete affine line up to an increasing
    continuous bijection of parameters, under future causal geodesic completeness and causality. -/
theorem hawking_penrose_affine_of_maximizing_causal_line
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ)
    {γ : ℝ → M} (hγ : (cones).IsCausalCurveOn γ univ)
    (hPast : IsPastInextendibleOn γ univ) (hFuture : IsFutureInextendibleOn γ univ)
    (hMax : ∀ a b : ℝ, a ≤ b →
      ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b)) :
    ∃ (v : TangentBundle I M) (clock : ℝ → ℝ),
      v.2 ∈ (cones).cone v.proj ∧ cov.geodesicDomain v = univ ∧
      Continuous clock ∧ StrictMono clock ∧ Function.Surjective clock ∧ clock 0 = 0 ∧
      (∀ t, γ t = cov.maximalGeodesic v (clock t)) ∧
      ∀ s t : ℝ, s ≤ t → let G := cov.maximalGeodesic v
        ENNReal.ofReal (lorentzianLength I G s t) = o.timeSeparation (G s) (G t) := by
  classical
  obtain ⟨O, _, hO₀, hO⟩ := cov.exists_isConvexOpen_subset
    (p := γ 0) BoundarylessManifold.isInteriorPoint (univ_mem : (univ : Set M) ∈ 𝓝 (γ 0))
  have hContinuous : Continuous γ := continuousOn_univ.1 hγ.continuousOn
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.1
    (hContinuous.continuousAt.preimage_mem_nhds (hO.isOpen.mem_nhds hO₀))
  let e := r / 2
  have he : 0 < e := by dsimp [e]; positivity
  have hLocal : MapsTo γ (Icc 0 e) O := by
    intro t ht
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    dsimp [e] at ht
    linarith [ht.2]
  let v := cov.displacement O (γ 0, γ e)
  have hv : v.2 ∈ (cones).cone v.proj := hO.displacement_mem_of_isCausalCurveOn hcov
    (hγ.mono (subset_univ _) ordConnected_Icc) he hLocal
  have hDom := hComplete v hv
  let Γ := cov.maximalGeodesic v
  have hΓ : (cones).IsCausalCurveOn Γ univ := by
    simpa only [hDom] using hcov.isPseudoMetricCompatible.isCausalCurveOn_maximalGeodesic hv
  have hInj : Function.Injective Γ := by
    intro s t hst
    rcases lt_trichotomy s t with hs | hEq | ht
    · have hPrec := hΓ.causalPrec_of_lt (mem_univ s) (mem_univ t) hs
      rw [← hst] at hPrec
      exact (hCausal (Γ s) hPrec).elim
    · exact hEq
    · have hPrec := hΓ.causalPrec_of_lt (mem_univ t) (mem_univ s) ht
      rw [hst] at hPrec
      exact (hCausal (Γ t) hPrec).elim
  have hWindows (a b : ℝ) (ha : a ≤ 0) (hb : e ≤ b) :
      ∃ f : Icc a b → ℝ, Continuous f ∧ StrictMono f ∧
        f ⟨0, ⟨ha, he.le.trans hb⟩⟩ = 0 ∧ (∀ t : Icc a b, γ t = Γ (f t)) ∧
        let lo := f ⟨a, le_rfl, ha.trans (he.le.trans hb)⟩
        let hi := f ⟨b, ha.trans (he.le.trans hb), le_rfl⟩
        ENNReal.ofReal (lorentzianLength I Γ lo hi) = o.timeSeparation (Γ lo) (Γ hi) := by
    have hab : a < b := ha.trans_lt (he.trans_le hb)
    have hSegment := hγ.mono (subset_univ (Icc a b)) ordConnected_Icc
    obtain ⟨δ, σ, hδ, hδCausal, hReparam, hδMax⟩ :=
      hcov.exists_isGeodesicOn_reparam hab hSegment
        (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) (hMax a b hab.le)
    let z₀ : Icc a b := ⟨0, ⟨ha, he.le.trans hb⟩⟩
    let z₁ : Icc a b := ⟨e, ⟨ha.trans he.le, hb⟩⟩
    let A : ℝ := σ z₀
    let B : ℝ := σ z₁
    let scale := B - A
    have hAB : A < B := σ.strictMono he
    have hScale : 0 < scale := sub_pos.2 hAB
    let aff (u : ℝ) := scale * u + A
    let g (u : ℝ) := δ (aff u)
    let D := aff ⁻¹' Icc (0 : ℝ) 1
    let f (t : Icc a b) : ℝ := ((σ t : ℝ) - A) / scale
    have hf (t : Icc a b) : aff (f t) = σ t := by
      dsimp [aff, f]
      field_simp [hScale.ne']
      <;> ring
    have hAff : Monotone aff := by
      intro u w huw
      exact add_le_add_left (mul_le_mul_of_nonneg_left huw hScale.le) _
    have hDC : IsPreconnected D :=
      (ordConnected_Icc (a := (0 : ℝ)) (b := 1) |>.preimage_mono hAff).isPreconnected
    have hD₀ : 0 ∈ D := by
      change aff 0 ∈ Icc (0 : ℝ) 1
      simpa [aff, A] using (σ z₀).2
    have hSub : Icc (0 : ℝ) 1 ⊆ D := by
      intro u hu
      change aff u ∈ Icc (0 : ℝ) 1
      have h₀ : aff 0 = A := by simp [aff]
      have h₁ : aff 1 = B := by dsimp [aff, scale]; ring
      have hlo := hAff hu.1
      have hhi := hAff hu.2
      rw [h₀] at hlo
      rw [h₁] at hhi
      exact ⟨(σ z₀).2.1.trans hlo, hhi.trans (σ z₁).2.2⟩
    have hG : cov.IsGeodesicOn g D := hδ.comp_mul_add scale A
    have hGMap (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        ∃ x : Icc a b, (x : ℝ) ∈ Icc 0 e ∧ g u = γ x := by
      let y : unitInterval := ⟨aff u, hSub hu⟩
      let x := σ.symm y
      have hx : σ x = y := σ.apply_symm_apply y
      have hlo : σ z₀ ≤ y := by
        change A ≤ aff u
        dsimp [aff]
        exact le_add_of_nonneg_left (mul_nonneg hScale.le hu.1)
      have hhi : y ≤ σ z₁ := by
        change aff u ≤ B
        dsimp [aff]
        nlinarith [mul_le_mul_of_nonneg_left hu.2 hScale.le]
      refine ⟨x, ⟨?_, ?_⟩, ?_⟩
      · have hx₀ := σ.symm.monotone hlo
        rw [σ.symm_apply_apply] at hx₀
        exact hx₀
      · have hx₁ := σ.symm.monotone hhi
        rw [σ.symm_apply_apply] at hx₁
        exact hx₁
      · rw [hReparam x, hx]
    have hG₀ : g 0 = γ 0 := by
      change δ (scale * 0 + A) = γ 0
      rw [mul_zero, zero_add]
      exact (hReparam z₀).symm
    have hGe : g 1 = γ e := by
      change δ (scale * 1 + A) = γ e
      rw [show scale * 1 + A = B by dsimp [scale]; ring]
      exact (hReparam z₁).symm
    have hInit : velocityWithin I g D 0 = v := by
      rw [← velocityWithin_subset hSub
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
        (hG.mdifferentiableWithinAt hD₀)]
      exact hO.velocityWithin_eq_displacement (pq := (γ 0, γ e))
        (hG.mono hSub (uniqueDiffOn_Icc zero_lt_one))
        hG₀ hGe (fun u hu ↦ by
          obtain ⟨x, hx, heq⟩ := hGMap u hu
          rw [heq]
          exact hLocal hx)
    have hEq := hG.eqOn_maximalGeodesic hDC hD₀
    rw [hInit] at hEq
    have hFContinuous : Continuous f :=
      ((continuous_subtype_val.comp σ.continuous).sub continuous_const).div_const _
    have hFMono : StrictMono f := by
      intro t u htu
      have hReal : (σ t : ℝ) < (σ u : ℝ) := σ.strictMono htu
      exact div_lt_div_of_pos_right (sub_lt_sub_right hReal A) hScale
    have hInD (t : Icc a b) : f t ∈ D := by
      change aff (f t) ∈ Icc (0 : ℝ) 1
      rw [hf]
      exact (σ t).2
    have hTrack (t : Icc a b) : γ t = Γ (f t) := by
      calc
        γ t = g (f t) := by rw [hReparam t, show g (f t) = δ (aff (f t)) from rfl, hf]
        _ = Γ (f t) := hEq (hInD t)
    refine ⟨f, hFContinuous, hFMono, by simp [f, A, z₀], hTrack, ?_⟩
    let l : Icc a b := ⟨a, le_rfl, hab.le⟩
    let r : Icc a b := ⟨b, hab.le, le_rfl⟩
    change ENNReal.ofReal (lorentzianLength I Γ (f l) (f r)) =
      o.timeSeparation (Γ (f l)) (Γ (f r))
    have hL : aff (f l) = 0 := by
      rw [hf]
      obtain ⟨u, hu⟩ := σ.surjective 0
      have h := σ.monotone (show l ≤ u from u.2.1)
      rw [hu] at h
      exact le_antisymm h (σ l).2.1
    have hR : aff (f r) = 1 := by
      rw [hf]
      obtain ⟨u, hu⟩ := σ.surjective 1
      have h := σ.monotone (show u ≤ r from u.2.2)
      rw [hu] at h
      exact le_antisymm (σ r).2.2 h
    have hOrder : f l ≤ f r := hFMono.monotone hab.le
    have hInc : Icc (f l) (f r) ⊆ D := by
      intro t ht
      change aff t ∈ Icc (0 : ℝ) 1
      rw [← hL, ← hR]
      exact ⟨hAff ht.1, hAff ht.2⟩
    have hDiff : ∀ᵐ t ∂volume.restrict (Icc (aff (f l)) (aff (f r))),
        MDifferentiableAt 𝓘(ℝ) I δ t := by
      rw [hL, hR]
      exact hδCausal.ae_velocity_mem.mono fun _ ht ↦ ht.1
    have hLen : lorentzianLength I g (f l) (f r) = lorentzianLength I δ 0 1 := by
      have h := lorentzianLength_comp_mul_add (γ := δ) (d := A) hScale hOrder hDiff
      change lorentzianLength I g (f l) (f r) =
        lorentzianLength I δ (aff (f l)) (aff (f r)) at h
      rwa [hL, hR] at h
    rw [← lorentzianLength_congr hOrder (hEq.mono hInc), hLen,
      ← hTrack l, ← hTrack r]
    exact hδMax
  have hExists (t : ℝ) : ∃ u, γ t = Γ u := by
    obtain ⟨f, _, _, _, hf, _⟩ := hWindows (min t 0) (max t e) (min_le_right _ _) (le_max_right _ _)
    exact ⟨_, hf ⟨t, min_le_left _ _, le_max_left _ _⟩⟩
  choose clock hClock using hExists
  have hLocalClock {a b : ℝ} (ha : a ≤ 0) (hb : e ≤ b) :
      ∃ f : Icc a b → ℝ, Continuous f ∧ StrictMono f ∧ ∀ t : Icc a b, clock t = f t := by
    obtain ⟨f, hfCont, hfMono, _, hf, _⟩ := hWindows a b ha hb
    exact ⟨f, hfCont, hfMono, fun t ↦ hInj ((hClock t).symm.trans (hf t))⟩
  have hMono : StrictMono clock := by
    intro s t hst
    obtain ⟨f, _, hfMono, hf⟩ := hLocalClock (a := min s 0) (b := max t e) (min_le_right _ _) (le_max_right _ _)
    let x : Icc (min s 0) (max t e) :=
      ⟨s, min_le_left _ _, hst.le.trans (le_max_left _ _)⟩
    let y : Icc (min s 0) (max t e) :=
      ⟨t, (min_le_left _ _).trans hst.le, le_max_left _ _⟩
    rw [hf x, hf y]
    exact hfMono hst
  have hCont : Continuous clock := by
    apply continuous_iff_continuousAt.2
    intro t
    let a := min (t - 1) 0
    let b := max (t + 1) e
    obtain ⟨f, hfCont, _, hf⟩ := hLocalClock (a := a) (b := b) (min_le_right _ _) (le_max_right _ _)
    have hOn : ContinuousOn clock (Icc a b) := by
      apply continuousOn_iff_continuous_domRestrict.2
      exact hfCont.congr (fun t ↦ (hf t).symm)
    exact hOn.continuousAt (Icc_mem_nhds
      ((min_le_left _ _).trans_lt (by linarith : t - 1 < t))
      ((by linarith : t < t + 1).trans_le (le_max_left _ _)))
  have hClock₀ : clock 0 = 0 := by
    obtain ⟨f, _, _, hf₀, hf, _⟩ := hWindows 0 e le_rfl le_rfl
    exact (hInj ((hClock 0).symm.trans (hf ⟨0, le_rfl, he.le⟩))).trans hf₀
  have hΓCont : Continuous Γ := continuousOn_univ.1 hΓ.continuousOn
  have hAbove : ¬ BddAbove (range clock) := by
    intro hBdd
    have hVal : Tendsto (fun t : (univ : Set ℝ) ↦ (t : ℝ)) atTop atTop :=
      tendsto_atTop.2 fun t ↦ (Filter.eventually_ge_atTop (⟨t, mem_univ t⟩ : (univ : Set ℝ))).mono fun _ h ↦ h
    exact hFuture (Γ (⨆ t, clock t)) (mem_univ _)
      (((hΓCont.continuousAt.tendsto.comp (tendsto_atTop_ciSup hMono.monotone hBdd)).comp hVal).congr
        (fun t ↦ (hClock t).symm))
  have hBelow : ¬ BddBelow (range clock) := by
    intro hBdd
    have hVal : Tendsto (fun t : (univ : Set ℝ) ↦ (t : ℝ)) atBot atBot :=
      tendsto_atBot.2 fun t ↦ (Filter.eventually_le_atBot (⟨t, mem_univ t⟩ : (univ : Set ℝ))).mono fun _ h ↦ h
    exact hPast (Γ (⨅ t, clock t)) (mem_univ _)
      (((hΓCont.continuousAt.tendsto.comp (tendsto_atBot_ciInf hMono.monotone hBdd)).comp hVal).congr
        (fun t ↦ (hClock t).symm))
  have hSurj : Function.Surjective clock := by
    intro u
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := not_bddBelow_iff.1 hBelow u
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddAbove_iff.1 hAbove u
    have hst : s ≤ t := hMono.le_iff_le.mp (hs.trans ht).le
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hst hCont.continuousOn ⟨hs.le, ht.le⟩
    exact ⟨x, hx⟩
  refine ⟨v, clock, hv, hDom, hCont, hMono, hSurj, hClock₀, hClock, ?_⟩
  intro s t hst
  obtain ⟨x, hx⟩ := hSurj s
  obtain ⟨y, hy⟩ := hSurj t
  let a := min x 0
  let b := max y e
  have hxy : x ≤ y := hMono.le_iff_le.1 (by rwa [hx, hy])
  have hab : a ≤ b := (min_le_left _ _).trans (hxy.trans (le_max_left _ _))
  obtain ⟨f, _, _, _, hf, hfMax⟩ :=
    hWindows a b (min_le_right _ _) (le_max_right _ _)
  let u : Icc a b := ⟨x, min_le_left _ _, hxy.trans (le_max_left _ _)⟩
  let w : Icc a b := ⟨y, (min_le_left _ _).trans hxy, le_max_left _ _⟩
  let l : Icc a b := ⟨a, le_rfl, hab⟩
  let r : Icc a b := ⟨b, hab, le_rfl⟩
  have hAgree (q : Icc a b) : clock q = f q := hInj ((hClock q).symm.trans (hf q))
  have hLower : f l ≤ s := by
    rw [← hAgree l, ← hx]
    exact hMono.monotone u.2.1
  have hUpper : t ≤ f r := by
    rw [← hAgree r, ← hy]
    exact hMono.monotone w.2.2
  change ENNReal.ofReal (lorentzianLength I Γ s t) = o.timeSeparation (Γ s) (Γ t)
  exact o.lorentzianLength_eq_timeSeparation_of_subset
    (hΓ.mono (subset_univ (Icc (f l) (f r))) ordConnected_Icc) hfMax hLower hst hUpper

/-- An achronal causal curve without endpoints is a complete affine geodesic up to an increasing
    continuous bijection of parameters, under future causal geodesic completeness and causality. -/
theorem hawking_penrose_affine_of_achronal_causal_line
    (hcov : cov.IsPseudoLeviCivitaConnection) (hCausal : (cones).IsCausal)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ)
    {γ : ℝ → M} (hγ : (cones).IsCausalCurveOn γ univ)
    (hPast : IsPastInextendibleOn γ univ) (hFuture : IsFutureInextendibleOn γ univ)
    (hAchronal : ∀ s t, ¬ (cones).ChronoLT (γ s) (γ t)) :
    ∃ (v : TangentBundle I M) (clock : ℝ → ℝ),
      v.2 ∈ (cones).cone v.proj ∧ cov.geodesicDomain v = univ ∧
      Continuous clock ∧ StrictMono clock ∧ Function.Surjective clock ∧ clock 0 = 0 ∧
      ∀ t, γ t = cov.maximalGeodesic v (clock t) := by
  have hMax (a b : ℝ) (hab : a ≤ b) :
      ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b) := by
    refine le_antisymm
      (o.lorentzianLength_le_timeSeparation hab (hγ.mono (subset_univ _) ordConnected_Icc)) ?_
    have hZero : o.timeSeparation (γ a) (γ b) = 0 := by
      exact le_antisymm (not_lt.mp (fun hPos ↦
        hAchronal a b ((o.timeSeparation_pos_iff o.isCausallyPlain_coneStructure).mp hPos))) bot_le
    rw [hZero]
    exact bot_le
  obtain ⟨v, clock, hv, hDom, hCont, hMono, hSurj, hAt, hTrack, _⟩ :=
    hawking_penrose_affine_of_maximizing_causal_line o hcov hCausal hComplete hγ hPast hFuture hMax
  exact ⟨v, clock, hv, hDom, hCont, hMono, hSurj, hAt, hTrack⟩

variable [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]

/-- The chronology and curvature assumptions exclude every failure of strong causality. -/
theorem hawking_penrose_strong_causality_of_chronology_complete
    (hcov : cov.IsPseudoLeviCivitaConnection) (hChronology : (cones).IsChronological)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ cov.ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      cov.geodesicDomain v = univ →
      ∃ t, let γ := cov.maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0) :
    (cones).IsStronglyCausalOn univ := by
  have hCausal := hawking_penrose_causality_of_chronology_complete
    o hcov hChronology hComplete hRicci hGeneric
  rw [(cones).isStronglyCausalOn_iff]
  intro p _
  by_contra hFail
  obtain ⟨γ, _, hγ, hPast, hFuture, hAchronal⟩ :=
    hawking_penrose_achronal_causal_line_of_not_stronglyCausalAt o hcov hCausal hFail
  obtain ⟨v, clock, hv, hDomain, _, _, hSurj, _, hClock⟩ :=
    hawking_penrose_affine_of_achronal_causal_line o hcov hCausal hComplete hγ hPast hFuture hAchronal
  let Γ := cov.maximalGeodesic v
  have hNontrivial : (cov.geodesicDomain v).Nontrivial := by
    rw [hDomain]
    exact ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩
  obtain ⟨hLine, hInitial⟩ := cov.isGeodesicOn_maximalGeodesic v hNontrivial
  rw [hDomain] at hLine hInitial
  have hAtZero : (velocityWithin I Γ univ 0).2 ∈ (cones).cone (Γ 0) :=
    (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) hInitial).mpr hv
  letI : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hFutureΓ (t : ℝ) : (velocity I Γ t).2 ∈ (cones).cone (Γ t) := by
    have hvAt := hLine.isParallelOn_velocityWithin.mem_cone
      hcov.isPseudoMetricCompatible ordConnected_univ (hLine.contMDiffOn_one uniqueDiffOn_univ)
      (mem_univ 0) (mem_univ t) hAtZero
    change (velocityWithin I Γ univ t).2 ∈ (cones).cone (Γ t) at hvAt
    have he := congrFun (velocityWithin_univ (I := I) Γ) t
    exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) he).mp hvAt
  have hRicciΓ (t : ℝ) : 0 ≤ cov.ricci (Γ t) (velocity I Γ t).2 (velocity I Γ t).2 := by
    obtain ⟨_, -, ht⟩ := o.mem_coneStructure_cone.mp (hFutureΓ t)
    exact hRicci _ _ ht.1
  let hi (n : ℕ) : ℝ := n + 1
  let lo (n : ℕ) : ℝ := -hi n
  have hHi : Tendsto hi atTop atTop :=
    tendsto_atTop.2 fun b ↦ by
      filter_upwards [tendsto_atTop.1 tendsto_natCast_atTop_atTop b] with n hn
      dsimp [hi]
      linarith
  have hLo : Tendsto lo atTop atBot := tendsto_neg_atTop_atBot.comp hHi
  obtain ⟨n, hn⟩ := (hawking_penrose_eventually_strict_loss_of_intrinsic_causal_curvature
    hcov Γ hLine (fun _ ↦ BoundarylessManifold.isInteriorPoint) hFutureΓ hRicciΓ
    (hGeneric v hv hDomain) lo hi hLo hHi).exists
  have hShortcut : (cones).ChronoLT (Γ (lo n)) (Γ (hi n)) :=
    (o.timeSeparation_pos_iff o.isCausallyPlain_coneStructure).mp (bot_le.trans_lt hn)
  obtain ⟨s, hs⟩ := hSurj (lo n)
  obtain ⟨t, ht⟩ := hSurj (hi n)
  exact hAchronal s t (by simpa only [hClock s, hClock t, hs, ht] using hShortcut)

end Coelestis.GeneralRelativity
