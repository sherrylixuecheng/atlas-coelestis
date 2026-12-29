import Coelestis.GeneralRelativity.HawkingPenroseOrbitProjection
import Coelestis.GeneralRelativity.HawkingPenroseSourceCore

/-!
# GR-14 · Noncompactness of the nonempty timelike horizon

If the horizon of a compact future horismos were compact, cover it by
finitely many neighborhoods whose causal intervals stay in larger compact
neighborhoods. From a point just after the horizon, an avoiding past
timelike ray leaves the corresponding compact neighborhood. A timelike
segment from the horismos to that earlier point has a last development
point on the horizon, where the construction repeats. Two visits to the
same cover member then enclose a point outside its compact neighborhood,
contradicting strong causality.

This is the finite-cover argument of Minguzzi, arXiv:1709.06494,
Lemma 2.7, using the timelike development and the original cones. The
compact source reduction, chronological boundary avoidance and last-exit
results supply the inputs. The statement uses no complete timelike flow
or ambient closedness of the causal relation.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  {C : ConeStructure I M}

/-- The nonempty timelike horizon of a compact future horismos is noncompact under strong
    causality and local chronological access. -/
theorem hawking_penrose_not_isCompact_nonempty_timelike_horizon
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hLocalPast : ∀ x, (C.chronoPast {x}).Nonempty)
    {S : Set M} (hS : IsCompact S) (hSNonempty : S.Nonempty)
    (hE : IsCompact (C.horismosFuture S))
    (hHorizon : (hawkingPenroseTimelikeHorizon C (C.horismosFuture S)).Nonempty) :
    ¬ IsCompact (hawkingPenroseTimelikeHorizon C (C.horismosFuture S)) := by
  classical
  intro hCompact
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let K := C.horismosFuture S
  let D := hawkingPenroseTimelikeFutureDevelopment C K
  let F := hawkingPenroseTimelikeHorizon C K
  let openFuture := C.chronoFuture S
  let frontierFuture := frontier openFuture
  obtain ⟨_, _, _, _, hCoreFuture, _⟩ := hawking_penrose_compact_source_chronological_core
    hClosed hPlain hStrong hStrong.isCausal.isChronological hS hSNonempty
  have hFromK : openFuture ⊆ C.chronoFuture K := by
    rw [show openFuture = C.chronoFuture (S \ C.chronoFuture S) from hCoreFuture.symm]
    exact C.chronoFuture_mono fun x hx ↦ ⟨⟨x, hx.1, C.causalLE_refl x⟩, hx.2⟩
  have hAfterHorizon {p x : M} (hp : p ∈ F) (hpx : C.ChronoLT p x) :
      x ∈ openFuture ∧ x ∉ D := by
    obtain ⟨η, hAt, hη, hInf⟩ := C.exists_isTimelikeCurveOn_Iic hLocalPast p
    obtain ⟨t, ht, hAtK⟩ := hp.1 η hη hInf hAt
    obtain ⟨a, ha, hSource⟩ := hAtK.1
    have hRel := hη.isCausalCurveOn.causalLE_of_le ht self_mem_Iic ht
    rw [hAt] at hRel
    exact ⟨⟨a, ha, ConeStructure.CausalLE.trans_chronoLT hPlain (hSource.trans hRel) hpx⟩,
      fun hxD ↦ hp.2 ⟨x, hxD, hpx⟩⟩
  have hNeighborhood (p : F) : ∃ (V U : Set M), IsCompact V ∧ IsOpen U ∧ (p : M) ∈ U ∧
      U ⊆ V ∧ ∀ x ∈ U, ∀ y, ∀ z ∈ U, C.CausalLE x y → C.CausalLE y z → y ∈ V := by
    obtain ⟨V, hV, hpV, _⟩ := exists_compact_subset isOpen_univ (mem_univ (p : M))
    have hVN : V ∈ 𝓝 (p : M) := mem_of_superset (isOpen_interior.mem_nhds hpV) interior_subset
    obtain ⟨W, hW, hWV, hBetween⟩ :=
      C.isStronglyCausalAt_iff_causalLE.1 (hStrong _ (mem_univ _)) V hVN
    obtain ⟨U, hUW, hU, hpU⟩ := mem_nhds_iff.1 hW
    exact ⟨V, U, hV, hU, hpU, hUW.trans hWV,
      fun x hx y z hz hxy hyz ↦ hBetween x (hUW hx) y z (hUW hz) hxy hyz⟩
  choose V U hV hU hOwn hUV hBetween using hNeighborhood
  obtain ⟨cover, hCover⟩ := hCompact.elim_finite_subcover U hU
    (fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hOwn ⟨p, hp⟩⟩)
  let index := {i : F // i ∈ cover}
  let State := {z : index × M // z.2 ∈ U z.1.1 ∧ z.2 ∈ openFuture ∧ z.2 ∉ D}
  have hCoverAt (p : M) (hp : p ∈ F) : ∃ i : index, p ∈ U i.1 := by
    obtain ⟨i, hi, hpU⟩ := mem_iUnion₂.1 (hCover hp)
    exact ⟨⟨i, hi⟩, hpU⟩
  have hFirst : Nonempty State := by
    obtain ⟨p, hp⟩ := hHorizon
    obtain ⟨i, hpU⟩ := hCoverAt p hp
    obtain ⟨x, hxU, hxF⟩ := mem_closure_iff_nhds.1 (hLocalFuture p) _
      ((hU i.1).mem_nhds hpU)
    obtain ⟨hxIn, hxOut⟩ := hAfterHorizon hp (C.mem_chronoFuture_singleton.1 hxF)
    exact ⟨⟨(i, x), hxU, hxIn, hxOut⟩⟩
  have hStep (s : State) : ∃ (s' : State) (z : M),
      z ∉ V s.1.1.1 ∧ C.ChronoLT s'.1.2 z ∧ C.ChronoLT z s.1.2 := by
    let i := s.1.1
    let x := s.1.2
    have hxIn : x ∈ openFuture := s.2.2.1
    have hxOut : x ∉ D := s.2.2.2
    have hxFront : x ∉ hawkingPenroseTimelikeFutureDevelopment C frontierFuture :=
      fun h ↦ hxOut ((hawking_penrose_timelike_development_horismos_iff_frontier
        hClosed hPlain hStrong hLocalFuture hS hxIn).2 h)
    change ¬ ∀ η : ℝ → M, C.IsTimelikeCurveOn η (Iic 0) → IsPastInextendibleOn η (Iic 0) →
      η 0 = x → ∃ t ∈ Iic (0 : ℝ), η t ∈ frontierFuture at hxFront
    obtain ⟨η, hNo⟩ := not_forall.mp hxFront
    obtain ⟨hη, hNo⟩ := Classical.not_imp.mp hNo
    obtain ⟨hInf, hNo⟩ := Classical.not_imp.mp hNo
    obtain ⟨hAt, hNoHit⟩ := Classical.not_imp.mp hNo
    have hηIn (t : ℝ) (ht : t ∈ Iic (0 : ℝ)) : η t ∈ openFuture := by
      by_contra hMiss
      have hTrace := isPreconnected_Iic.image η hη.continuousOn
      obtain ⟨_, ⟨u, hu, rfl⟩, hFront⟩ := hTrace.inter_frontier_nonempty
        ⟨x, ⟨0, self_mem_Iic, hAt⟩, hxIn⟩ ⟨η t, ⟨t, ht, rfl⟩, hMiss⟩
      exact hNoHit ⟨u, hu, hFront⟩
    have hReflect : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext t; simp
    have hRev := hη.isCausalCurveOn.comp_neg
    have hRevInf := isFutureInextendibleIn_comp_neg_iff.2 hInf
    rw [hReflect] at hRev hRevInf
    have hRevStrong : C.reverse.IsStronglyCausalOn (V i.1) :=
      C.isStronglyCausalOn_reverse_iff.2 (hStrong.mono (subset_univ _))
    obtain ⟨a, haOut, haOne⟩ := ((ConeStructure.IsStronglyCausalOn.eventually_notMem
      (hV i.1) hRevStrong hRev hRevInf).and (eventually_ge_atTop (⟨1, mem_Ici.mpr zero_le_one⟩ : Ici (0 : ℝ)))).exists
    let b : ℝ := -(a : ℝ)
    let z := η b
    have hb : b < 0 := neg_neg_of_pos (zero_lt_one.trans_le (show (1 : ℝ) ≤ (a : ℝ) from haOne))
    have hzOut : z ∉ V i.1 := haOut
    have hzIn : z ∈ openFuture := hηIn b hb.le
    have hzx : C.ChronoLT z x := by
      rw [← hAt]
      exact hη.chronoLT_of_lt hb.le self_mem_Iic hb
    have hzD : z ∉ D := by
      intro hzD
      let ρ (t : ℝ) := η (1 * t + b)
      have hB : Iic (0 : ℝ) ∩ Iic b = Iic b :=
        inter_eq_right.mpr (Iic_subset_Iic.2 hb.le)
      have hOld := hη.mono (Iic_subset_Iic.2 hb.le) ordConnected_Iic
      have hOldInf := (isPastInextendibleIn_inter_Iic (D := univ) (γ := η) hb.le).2 hInf
      rw [hB] at hOldInf
      have hShift : (fun t : ℝ ↦ 1 * t + b) ⁻¹' Iic b = Iic 0 := by
        ext t
        simp only [mem_preimage, mem_Iic, one_mul, add_le_iff_nonpos_left]
      have hρ := hOld.comp_mul_add_of_pos one_pos b
      have hρInf := (isPastInextendibleIn_comp_mul_add_iff one_pos (b := b)).2 hOldInf
      rw [hShift] at hρ hρInf
      have hAtZ : ρ 0 = z := by simp only [ρ, mul_zero, zero_add, z]
      obtain ⟨t, ht, hHit⟩ := hzD ρ hρ hρInf hAtZ
      have hParam : (1 : ℝ) * t + b ∈ Iic 0 := by
        apply mem_Iic.mpr
        rw [one_mul]
        exact add_nonpos (mem_Iic.mp ht) hb.le
      exact hHit.2 (hηIn (1 * t + b) hParam)
    obtain ⟨p, hpK, hpz⟩ := hFromK hzIn
    obtain ⟨δ, hδ, hStart, hEnd⟩ := hpz
    have hδ₀ : δ 0 ∈ K := hStart.symm ▸ hpK
    have hδ₁ : δ 1 ∉ D := hEnd.symm ▸ hzD
    obtain ⟨t, ht, htF, hLeave⟩ := hawking_penrose_last_exit_on_timelike_horizon
      hClosed hPlain hStrong hLocalFuture hS hE hδ hδ₀ hδ₁
    obtain ⟨j, htU⟩ := hCoverAt (δ t) htF
    have hClose : Tendsto δ (𝓝[>] t) (𝓝 (δ t)) :=
      (hδ.continuousOn t ⟨ht.1, ht.2.le⟩).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht.2) fun u hu ↦
          ⟨ht.1.trans hu.1.le, hu.2.le⟩))
    obtain ⟨u, huU, hu⟩ := ((hClose.eventually ((hU j.1).mem_nhds htU)).and
      (Ioo_mem_nhdsGT ht.2)).exists
    have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1.le, hu.2.le⟩
    obtain ⟨p₀, hp₀S, hp₀δ⟩ := hδ₀.1
    have hδIn : δ u ∈ openFuture := ⟨p₀, hp₀S, ConeStructure.CausalLE.trans_chronoLT hPlain hp₀δ
      (hδ.chronoLT_of_lt ⟨le_rfl, zero_le_one⟩ huIcc (ht.1.trans_lt hu.1))⟩
    refine ⟨⟨(j, δ u), huU, hδIn, hLeave u ⟨hu.1, hu.2.le⟩⟩, z, hzOut, ?_, hzx⟩
    rw [← hEnd]
    exact hδ.chronoLT_of_lt huIcc ⟨zero_le_one, le_rfl⟩ hu.2
  choose advance detour hOutside hBefore hAfter using hStep
  let track (n : ℕ) := advance^[n] (Classical.choice hFirst)
  have hSucc (n : ℕ) : track (n + 1) = advance (track n) :=
    Function.iterate_succ_apply' _ _ _
  have hOrder {m n : ℕ} (hmn : m ≤ n) : C.CausalLE (track n).1.2 (track m).1.2 := by
    induction n, hmn using Nat.le_induction with
    | base => exact C.causalLE_refl _
    | succ n _ ih =>
      rw [hSucc]
      exact ((hBefore (track n)).trans (hAfter (track n))).causalLE.trans ih
  let indices (n : ℕ) : index := (track n).1.1
  haveI : Finite index := Finite.of_fintype _
  obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite indices
  have hRepeat : ∃ m n : ℕ, m < n ∧ indices m = indices n := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨m, n, hlt, heq⟩
    · exact ⟨n, m, hgt, heq.symm⟩
  obtain ⟨m, n, hmn, heq⟩ := hRepeat
  have hxU : (track n).1.2 ∈ U (indices m).1 := by
    rw [heq]
    exact (track n).2.1
  have hStepBack := hOrder (show m + 1 ≤ n from hmn)
  rw [hSucc] at hStepBack
  have hHit := hBetween (indices m).1 (track n).1.2 hxU (detour (track m))
    (track m).1.2 (track m).2.1 (hStepBack.trans (hBefore (track m)).causalLE)
    (hAfter (track m)).causalLE
  exact hOutside (track m) hHit

/-- A compact future horismos supplies a future-inextendible maximal timelike orbit
    staying in its timelike development. -/
theorem hawking_penrose_horismos_orbit_in_timelike_development
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hLocalPast : ∀ x, (C.chronoPast {x}).Nonempty)
    {S : Set M} (hS : IsCompact S) (hSNonempty : S.Nonempty)
    (hE : IsCompact (C.horismosFuture S)) :
    ∃ p ∈ C.horismosFuture S,
      let γ := maximalIntegralCurve v p
      let d := maximalIntegralCurveDomain v p ∩ Ici 0
      C.IsTimelikeCurveOn γ d ∧ IsFutureInextendibleOn γ d ∧
        MapsTo γ d (hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) := by
  have hChronology := hStrong.isCausal.isChronological
  obtain ⟨p, hpS, hMin⟩ := hS.exists_forall_not_chronoLT hSNonempty hChronology
  have hEne : (C.horismosFuture S).Nonempty := by
    refine ⟨p, ⟨p, hpS, C.causalLE_refl p⟩, ?_⟩
    rintro ⟨q, hqS, hqp⟩
    exact hMin q hqS hqp
  have hHorizon : hawkingPenroseTimelikeHorizon C (C.horismosFuture S) = ∅ ∨
      ¬ IsCompact (hawkingPenroseTimelikeHorizon C (C.horismosFuture S)) := by
    by_cases hEmpty : hawkingPenroseTimelikeHorizon C (C.horismosFuture S) = ∅
    · exact Or.inl hEmpty
    · exact Or.inr (hawking_penrose_not_isCompact_nonempty_timelike_horizon hClosed hPlain hStrong
        hLocalFuture hLocalPast hS hSNonempty hE (nonempty_iff_ne_empty.2 hEmpty))
  exact hawking_penrose_horismos_orbit_avoiding_horizon hv hb hTimelike hClosed hPlain hStrong
    hLocalFuture hS hE hEne hHorizon

end Coelestis.GeneralRelativity
