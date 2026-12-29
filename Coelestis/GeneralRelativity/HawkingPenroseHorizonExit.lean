import Coelestis.GeneralRelativity.HawkingPenroseBoundaryAvoidance

/-!
# GR-14 · Last exit from a timelike development

For a compact horismos, the timelike development is closed under strong
causality. A timelike segment from that horismos to a point outside the
development has a last point in it. The last point is in the future
horizon defined by subtracting the chronological past of the development.
If it were chronologically before another development point, the
causal-to-timelike avoidance result would force later segment points
back into the development.

This supplies the last-exit step of Minguzzi, arXiv:1709.06494, Lemma 2.7.
It uses the original cones. Noncompactness of the horizon and its projection
along a complete timelike flow are separate steps.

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

/-- The future end of the timelike development, defined by excluding its chronological past. -/
def hawkingPenroseTimelikeHorizon (C : ConeStructure I M) (K : Set M) : Set M :=
  hawkingPenroseTimelikeFutureDevelopment C K \
    C.chronoPast (hawkingPenroseTimelikeFutureDevelopment C K)

/-- For a closed cut, its timelike horizon is closed and achronal. -/
theorem hawking_penrose_timelike_horizon_closed_achronal
    {K : Set M} (hK : IsClosed K) (hStrong : C.IsStronglyCausalOn Kᶜ) :
    IsClosed (hawkingPenroseTimelikeHorizon C K) ∧ C.IsAchronal (hawkingPenroseTimelikeHorizon C K) := by
  refine ⟨(hawking_penrose_isClosed_timelike_development hK hStrong).sdiff
    (C.isOpen_chronoPast _), ?_⟩
  intro x hx y hy hxy
  exact hx.2 ⟨y, hy.1, hxy⟩

/-- A segment leaving the timelike development of a compact horismos
    has a last development point on its future horizon. -/
theorem hawking_penrose_last_exit_on_timelike_horizon
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S) (hE : IsCompact (C.horismosFuture S))
    {δ : ℝ → M} (hδ : C.IsTimelikeCurveOn δ (Icc 0 1))
    (hFrom : δ 0 ∈ C.horismosFuture S)
    (hTo : δ 1 ∉ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) :
    ∃ t ∈ Ico (0 : ℝ) 1, δ t ∈ hawkingPenroseTimelikeHorizon C (C.horismosFuture S) ∧
      ∀ u ∈ Ioc t 1, δ u ∉ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S) := by
  let D := hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)
  have hD : IsClosed D :=
    hawking_penrose_isClosed_timelike_development hE.isClosed (hStrong.mono (subset_univ _))
  let visits := Icc (0 : ℝ) 1 ∩ δ ⁻¹' D
  have hVisits : IsClosed visits :=
    hδ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hD
  have hCompact : IsCompact visits := isCompact_Icc.of_isClosed_subset hVisits inter_subset_left
  have hAtZero : (0 : ℝ) ∈ visits := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    intro η _ _ hAt
    exact ⟨0, self_mem_Iic, hAt.symm ▸ hFrom⟩
  let t := sSup visits
  have hLast : IsGreatest visits t := hCompact.isGreatest_sSup ⟨0, hAtZero⟩
  have ht : t ∈ Ico (0 : ℝ) 1 := by
    refine ⟨hLast.1.1.1, lt_of_le_of_ne hLast.1.1.2 ?_⟩
    intro ht₁
    exact hTo (ht₁ ▸ hLast.1.2)
  have hAfter (u : ℝ) (hu : u ∈ Ioc t 1) : δ u ∉ D := fun h ↦
    (not_le_of_gt hu.1) (hLast.2 ⟨⟨ht.1.trans hu.1.le, hu.2⟩, h⟩)
  refine ⟨t, ht, ⟨hLast.1.2, ?_⟩, hAfter⟩
  rintro ⟨q, hq, hChrono⟩
  have hTendsto : Tendsto δ (𝓝[>] t) (𝓝 (δ t)) :=
    (hδ.continuousOn t hLast.1.1).tendsto.mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT ht.2) fun _ hu ↦
        ⟨ht.1.trans hu.1.le, hu.2⟩))
  have hNear : ∀ᶠ u in 𝓝[>] t, δ u ∈ C.chronoPast {q} :=
    hTendsto.eventually ((C.isOpen_chronoPast {q}).mem_nhds (C.mem_chronoPast_singleton.2 hChrono))
  obtain ⟨u, huNear, hu⟩ := (hNear.and (Ioc_mem_nhdsGT ht.2)).exists
  have hSegment : C.ChronoLT (δ 0) (δ u) := hδ.chronoLT_of_lt
    ⟨le_rfl, zero_le_one⟩ ⟨ht.1.trans hu.1.le, hu.2⟩ (ht.1.trans_lt hu.1)
  obtain ⟨p, hpS, hp0⟩ := hFrom.1
  have hIn : δ u ∈ C.chronoFuture S :=
    ⟨p, hpS, ConeStructure.CausalLE.trans_chronoLT hPlain hp0 hSegment⟩
  have hInside := hawking_penrose_causal_development_before_timelike_development
    hClosed hPlain hStrong hLocal hS hIn (C.mem_chronoPast_singleton.1 huNear) hq
  exact hAfter u hu fun η hη hInf hAt ↦ hInside η hη.isCausalCurveOn hInf hAt

/-- A future timelike orbit issued from the horismos stays in the timelike development
    exactly when its future half avoids the horizon. -/
theorem hawking_penrose_timelike_orbit_stays_iff_avoids_horizon
    [T2Space M] [SigmaCompactSpace M]
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S) (hE : IsCompact (C.horismosFuture S))
    {γ : ℝ → M} (hγ : C.IsTimelikeCurveOn γ (Ici 0))
    (hFrom : γ 0 ∈ C.horismosFuture S) :
    MapsTo γ (Ici 0) (hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) ↔
      ∀ t ∈ Ici (0 : ℝ), γ t ∉ hawkingPenroseTimelikeHorizon C (C.horismosFuture S) := by
  constructor
  · intro hStay t ht hHorizon
    have htNext : t + 1 ∈ Ici 0 := mem_Ici.2 ((mem_Ici.1 ht).trans (by linarith))
    exact hHorizon.2 ⟨γ (t + 1), hStay htNext, hγ.chronoLT_of_lt ht htNext (by linarith)⟩
  · intro hAvoid t ht
    by_contra hOut
    have htPos : 0 < t := lt_of_le_of_ne ht fun ht₀ ↦ by
      subst t
      apply hOut
      intro η _ _ hη
      exact ⟨0, self_mem_Iic, hη.symm ▸ hFrom⟩
    let δ (u : ℝ) := γ (t * u + 0)
    have hPreimage : (fun u : ℝ ↦ t * u + 0) ⁻¹' Ici 0 = Ici 0 := by
      ext u
      simp only [mem_preimage, mem_Ici, add_zero]
      exact ⟨fun hu ↦ nonneg_of_mul_nonneg_right hu htPos, mul_nonneg htPos.le⟩
    have hδLong := hγ.comp_mul_add_of_pos htPos 0
    rw [hPreimage] at hδLong
    have hδ : C.IsTimelikeCurveOn δ (Icc 0 1) := hδLong.mono (fun _ hu ↦ hu.1) ordConnected_Icc
    have hδ₀ : δ 0 ∈ C.horismosFuture S := by simpa only [δ, mul_zero, add_zero] using hFrom
    have hδ₁ : δ 1 ∉ hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S) := by
      simpa only [δ, mul_one, add_zero] using hOut
    obtain ⟨u, hu, hH, _⟩ :=
      hawking_penrose_last_exit_on_timelike_horizon hClosed hPlain hStrong hLocal hS hE hδ hδ₀ hδ₁
    exact hAvoid (t * u + 0) (by simp only [mem_Ici, add_zero]; exact mul_nonneg htPos.le hu.1) hH

end Coelestis.GeneralRelativity
