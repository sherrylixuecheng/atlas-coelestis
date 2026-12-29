import Coelestis.GeneralRelativity.HawkingPenroseDevelopment
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Cauchy

/-!
# GR-14 · Timelike avoidance of the chronological boundary

A past-inextendible causal ray in the closure of a chronological future can
be approached at escaping samples by a timelike chain on the interior side.
Each step uses causal push-up and the local accumulation of chronological
futures. The chain gives a past-inextendible timelike ray to any point
timelike to the future of the original ray's endpoint.

It follows that the timelike developments of a compact source's future
horismos and chronological frontier coincide on its chronological future.
The same cone structure is used throughout. This is the boundary-avoidance
step of Minguzzi, arXiv:1709.06494, Lemma 2.7. The existence of an orbit
remaining in the eventual causal development still requires the horizon
argument.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace.MetrizableSpace M]
  {C : ConeStructure I M}

/-- Push a past-inextendible causal ray on the closure side into the open chronological future,
    keeping a prescribed timelike future endpoint. -/
theorem hawking_penrose_timelike_past_inside_chronoFuture
    (hPlain : C.IsCausallyPlain) (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} {ζ : ℝ → M} (hζ : C.IsCausalCurveOn ζ (Iic 0))
    (hInext : IsPastInextendibleOn ζ (Iic 0))
    (hClosure : MapsTo ζ (Iic 0) (closure (C.chronoFuture S)))
    {q : M} (hEnd : C.ChronoLT (ζ 0) q) :
    ∃ η : ℝ → M, η 0 = q ∧ C.IsTimelikeCurveOn η (Iic 0) ∧
      IsPastInextendibleOn η (Iic 0) ∧ MapsTo η (Iic 0) (C.chronoFuture S) := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric M
  let sample (n : ℕ) := ζ (-(n : ℝ))
  let radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hPastOrder (n : ℕ) : C.CausalLE (sample (n + 1)) (sample n) :=
    hζ.causalLE_of_le (a := -((n + 1 : ℕ) : ℝ)) (b := -(n : ℝ))
      (mem_Iic.2 (neg_nonpos.mpr (Nat.cast_nonneg (n + 1))))
      (mem_Iic.2 (neg_nonpos.mpr (Nat.cast_nonneg n)))
      (neg_le_neg (by exact_mod_cast Nat.le_succ n))
  have hStep (n : ℕ) (y : M) (hy : C.ChronoLT (sample n) y) :
      ∃ x, C.ChronoLT (sample (n + 1)) x ∧ C.ChronoLT x y ∧
        dist x (sample (n + 1)) < radius (n + 1) := by
    have hPre := ConeStructure.CausalLE.trans_chronoLT hPlain (hPastOrder n) hy
    have hN := inter_mem ((C.isOpen_chronoPast {y}).mem_nhds (C.mem_chronoPast_singleton.2 hPre))
      (Metric.ball_mem_nhds (sample (n + 1)) (by change 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1); positivity))
    obtain ⟨x, hx, hFuture⟩ := mem_closure_iff_nhds.1 (hLocal (sample (n + 1))) _ hN
    exact ⟨x, C.mem_chronoFuture_singleton.1 hFuture, C.mem_chronoPast_singleton.1 hx.1,
      Metric.mem_ball.1 hx.2⟩
  let chain : (n : ℕ) → {y : M // C.ChronoLT (sample n) y} :=
    Nat.rec (motive := fun n => {y : M // C.ChronoLT (sample n) y})
      ⟨q, by simpa only [sample, Nat.cast_zero, neg_zero] using hEnd⟩
      (fun n y => let h := hStep n y.1 y.2; ⟨h.choose, h.choose_spec.1⟩)
  have hChain (n : ℕ) : C.reverse.ChronoLT (chain n).1 (chain (n + 1)).1 :=
    C.reverse_chronoLT_iff.2 (hStep n (chain n).1 (chain n).2).choose_spec.2.1
  have hIn (n : ℕ) : (chain n).1 ∈ C.chronoFuture S := by
    have hFromClosure := hClosure (show -(n : ℝ) ∈ Iic (0 : ℝ) from mem_Iic.mpr (neg_nonpos.mpr (Nat.cast_nonneg n)))
    obtain ⟨y, hY, hYS⟩ := mem_closure_iff_nhds.1 hFromClosure _
      ((C.isOpen_chronoPast {(chain n).1}).mem_nhds (C.mem_chronoPast_singleton.2 (chain n).2))
    obtain ⟨x, hx, hXY⟩ := hYS
    exact ⟨x, hx, hXY.trans (C.mem_chronoPast_singleton.1 hY)⟩
  have hDist : Tendsto (fun n ↦ dist (chain n).1 (sample n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (hStep m (chain m).1 (chain m).2).choose_spec.2.2.le
  have hPreimage : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext t; simp
  have hReverseCausal := hζ.comp_neg
  have hReverseInf := (isFutureInextendibleIn_comp_neg_iff.2 hInext)
  rw [hPreimage] at hReverseCausal hReverseInf
  have hSamples : Tendsto
      (fun n : ℕ ↦ (⟨(n : ℝ), mem_Ici.mpr (Nat.cast_nonneg n)⟩ : Ici (0 : ℝ))) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact (tendsto_atTop.1 hNat (b : ℝ)).mono fun n h ↦
      show (b : ℝ) ≤ (n : ℝ) from h
  have hNoLimit (y : M) : ¬ Tendsto (fun n ↦ (chain n).1) atTop (𝓝 y) := by
    intro hLimit
    have hSampleLim := hLimit.congr_dist hDist
    let L := insert y (range sample)
    have hL : IsCompact L := hSampleLim.isCompact_insert_range
    have hStrongL : C.reverse.IsStronglyCausalOn L :=
      C.isStronglyCausalOn_reverse_iff.2 (hStrong.mono (subset_univ _))
    have hEscape := hSamples.eventually (ConeStructure.IsStronglyCausalOn.eventually_notMem
      hL hStrongL hReverseCausal hReverseInf)
    obtain ⟨n, hn⟩ := hEscape.exists
    exact hn (mem_insert_of_mem _ (mem_range_self n))
  obtain ⟨ρ, hρ, hTrack⟩ := C.reverse.exists_isTimelikeCurveOn_Ici_of_chronoLT hChain
  have hρInf : IsFutureInextendibleOn ρ (Ici 0) :=
    isFutureInextendibleIn_of_seq (fun n ↦ mem_Ici.mpr (Nat.cast_nonneg n)) tendsto_natCast_atTop_atTop
      (fun y _ hy ↦ hNoLimit y (by simpa only [hTrack] using hy))
  have hFinalPreimage : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext t; simp
  have hη := hρ.comp_neg
  have hηInf := isPastInextendibleIn_comp_neg_iff.2 hρInf
  rw [ConeStructure.reverse_reverse, hFinalPreimage] at hη
  rw [hFinalPreimage] at hηInf
  refine ⟨fun t ↦ ρ (-t), ?_, hη, hηInf, ?_⟩
  · change ρ (-0) = q
    rw [neg_zero]
    exact hTrack 0
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (-t)
    have hOrdered := C.reverse_chronoLT_iff.1
      (hρ.chronoLT_of_lt (a := -t) (b := (n : ℝ)) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.1 ht)))
        (mem_Ici.mpr (Nat.cast_nonneg n)) hn)
    rw [hTrack] at hOrdered
    obtain ⟨x, hx, hChrono⟩ := hIn n
    exact ⟨x, hx, hChrono.trans hOrdered⟩

/-- For points in the chronological future of a compact source, the horismos and the
    chronological frontier have the same timelike future development. -/
theorem hawking_penrose_timelike_development_horismos_iff_frontier
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S) {q : M} (hQ : q ∈ C.chronoFuture S) :
    q ∈ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S) ↔
      q ∈ hawkingPenroseTimelikeFutureDevelopment C (frontier (C.chronoFuture S)) := by
  classical
  have hOpen := C.isOpen_chronoFuture S
  have hE : C.horismosFuture S ⊆ frontier (C.chronoFuture S) := by
    rw [frontier, hOpen.interior_eq]
    exact fun _ hx ↦
      ⟨C.causalFuture_subset_closure_chronoFuture hPlain (fun x _ ↦ hLocal x) hx.1, hx.2⟩
  constructor
  · intro h η hη hInf hAt
    obtain ⟨t, ht, hHit⟩ := h η hη hInf hAt
    exact ⟨t, ht, hE hHit⟩
  · intro hFront
    by_contra hNo
    change ¬ ∀ η : ℝ → M, C.IsTimelikeCurveOn η (Iic 0) → IsPastInextendibleOn η (Iic 0) →
      η 0 = q → ∃ t ∈ Iic (0 : ℝ), η t ∈ C.horismosFuture S at hNo
    obtain ⟨η, hNo⟩ := not_forall.mp hNo
    obtain ⟨hη, hNo⟩ := Classical.not_imp.mp hNo
    obtain ⟨hInf, hNo⟩ := Classical.not_imp.mp hNo
    obtain ⟨hAt, hNo⟩ := Classical.not_imp.mp hNo
    obtain ⟨t, ht, hHit⟩ := hFront η hη hInf hAt
    have hNotHorismos : η t ∉ C.horismosFuture S := fun h ↦ hNo ⟨t, ht, h⟩
    have hNeg : t < 0 := lt_of_le_of_ne ht fun ht₀ ↦ by
      rw [ht₀, hAt, frontier, hOpen.interior_eq] at hHit
      exact hHit.2 hQ
    obtain ⟨ζ, hζ₀, hζ, hζInf, hζBoundary⟩ :=
      hawking_penrose_past_ray_on_frontier_outside_horismos hClosed hPlain hS
        (fun x _ ↦ hLocal x) hHit hNotHorismos
    have hEnd : C.ChronoLT (ζ 0) q := by
      rw [hζ₀, ← hAt]
      exact hη.chronoLT_of_lt ht self_mem_Iic hNeg
    have hClosure : MapsTo ζ (Iic 0) (closure (C.chronoFuture S)) := fun _ hu ↦
      (hζBoundary hu).1.1
    obtain ⟨σ, hσ₀, hσ, hσInf, hσIn⟩ :=
      hawking_penrose_timelike_past_inside_chronoFuture hPlain hStrong hLocal hζ hζInf hClosure hEnd
    obtain ⟨u, hu, hσHit⟩ := hFront σ hσ hσInf hσ₀
    rw [frontier, hOpen.interior_eq] at hσHit
    exact hσHit.2 (hσIn hu)

/-- A point in the chronological future of the source that is timelike before the horismos's
    timelike development lies in the causal development of the horismos. -/
theorem hawking_penrose_causal_development_before_timelike_development
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S)
    {p q : M} (hP : p ∈ C.chronoFuture S) (hOrder : C.ChronoLT p q)
    (hQ : q ∈ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) :
    p ∈ hawkingPenroseFutureDevelopment C (C.horismosFuture S) := by
  classical
  intro η hη hInf hAt
  by_contra hNo
  have hOpen := C.isOpen_chronoFuture S
  have hSeed : ∃ ζ : ℝ → M, C.IsCausalCurveOn ζ (Iic 0) ∧
      IsPastInextendibleOn ζ (Iic 0) ∧ MapsTo ζ (Iic 0) (closure (C.chronoFuture S)) ∧
      C.ChronoLT (ζ 0) q := by
    by_cases hHit : ∃ t ∈ Iic (0 : ℝ), η t ∈ frontier (C.chronoFuture S)
    · obtain ⟨t, ht, hFront⟩ := hHit
      have hNoE : η t ∉ C.horismosFuture S := fun h ↦ hNo ⟨t, ht, h⟩
      obtain ⟨ζ, hζAt, hζ, hζInf, hζOn⟩ :=
        hawking_penrose_past_ray_on_frontier_outside_horismos hClosed hPlain hS
          (fun x _ ↦ hLocal x) hFront hNoE
      have hToP := hη.causalLE_of_le ht self_mem_Iic ht
      rw [hAt] at hToP
      refine ⟨ζ, hζ, hζInf, fun _ hs ↦ (hζOn hs).1.1, ?_⟩
      rw [hζAt]
      exact ConeStructure.CausalLE.trans_chronoLT hPlain hToP hOrder
    · let trace := η '' Iic (0 : ℝ)
      have hTrace : IsPreconnected trace := isPreconnected_Iic.image η hη.continuousOn
      have hCover : trace ⊆ C.chronoFuture S ∪ (closure (C.chronoFuture S))ᶜ := by
        rintro y ⟨t, ht, rfl⟩
        by_cases hIn : η t ∈ C.chronoFuture S
        · exact Or.inl hIn
        · refine Or.inr fun hc ↦ hHit ⟨t, ht, ?_⟩
          rw [frontier, hOpen.interior_eq]
          exact ⟨hc, hIn⟩
      have hTraceIn : trace ⊆ C.chronoFuture S := hTrace.subset_left_of_subset_union
        hOpen isClosed_closure.isOpen_compl
        (disjoint_left.2 fun _ hIn hOut ↦ hOut (subset_closure hIn))
        hCover ⟨p, ⟨0, self_mem_Iic, hAt⟩, hP⟩
      exact ⟨η, hη, hInf, fun t ht ↦ subset_closure (hTraceIn ⟨t, ht, rfl⟩), hAt.symm ▸ hOrder⟩
  obtain ⟨ζ, hζ, hζInf, hζOn, hζTo⟩ := hSeed
  obtain ⟨σ, hσ₀, hσ, hσInf, hσOn⟩ :=
    hawking_penrose_timelike_past_inside_chronoFuture hPlain hStrong hLocal hζ hζInf hζOn hζTo
  obtain ⟨s, hs, hσE⟩ := hQ σ hσ hσInf hσ₀
  exact hσE.2 (hσOn hs)

end Coelestis.GeneralRelativity
