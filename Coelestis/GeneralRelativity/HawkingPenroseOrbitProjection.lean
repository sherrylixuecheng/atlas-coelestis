import Coelestis.GeneralRelativity.HawkingPenroseHorizonExit
import Coelestis.GeneralRelativity.HawkingPenroseRayParameters
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection

/-!
# GR-14 · Relative orbit projection for the horismos and horizon

A maximal timelike flow has a continuous hitting time on any set of
starting points whose orbits meet the same achronal section. This adapts
the vendored bracketing proof for all starting points to the subtype of
starting points that actually meet the section. Two achronal sections
met by the same orbits are thereby homeomorphic.

A noncompact horizon cannot meet every orbit of its compact horismos
if its orbits hit the horismos to the past. Reparametrizing each maximal
past interval proves these hits using the half-line definition of future
development. The resulting horizon-avoiding orbit stays in the timelike
development and is future inextendible on its maximal future parameter
interval. Horizon noncompactness is explicit.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. The relative bracketing adapts
`ConeStructure.IsAchronal.continuous_of_forall_mem` from Projection.lean.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {C : ConeStructure I M} {v : (x : M) → TangentSpace I x}

local notation "flow" => maximalIntegralCurve v
local notation "dom" => maximalIntegralCurveDomain v

/-- Restrict the starting points of the vendor bracketing argument to an arbitrary subtype. -/
theorem hawking_penrose_continuous_relative_hitting_time
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    {A B : Set M} (hA : C.IsAchronal A) {τ : B → ℝ}
    (hτ : ∀ x : B, τ x ∈ dom x ∧ flow x (τ x) ∈ A) :
    Continuous τ ∧ Continuous (fun x : B ↦ flow x (τ x)) := by
  have hOrbit := ConeStructure.isTimelikeCurveOn_maximalIntegralCurve (C := C) hv hTimelike
  have hTime : Continuous τ := by
    refine continuous_iff_continuousAt.2 fun x ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb' ↦ ?_⟩
      <;> obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
        (isOpen_maximalIntegralCurveDomain_of_isTangentToBoundary hv hb x) _ (hτ x).1
    · let s := max a (τ x - ε / 2)
      have hs : s < τ x := max_lt ha (by linarith)
      have hsLower : τ x - ε / 2 ≤ s := le_max_right _ _
      have hD : s ∈ dom x := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      have hBefore : flow x s ∈ C.chronoPast A :=
        ⟨_, (hτ x).2, (hOrbit x).chronoLT_of_lt hD (hτ x).1 hs⟩
      have hNear := (continuous_subtype_val.tendsto x).eventually
        (eventually_mem_maximalIntegralCurveDomain_and_mem hv hb hD (C.isOpen_chronoPast A) hBefore)
      filter_upwards [hNear] with y hy
      exact (le_max_left _ _).trans_lt
        (hA.lt_of_mem_chronoPast (hOrbit y) hy.1 (hτ y).1 hy.2 (hτ y).2)
    · let s := min b (τ x + ε / 2)
      have hs : τ x < s := lt_min hb' (by linarith)
      have hsUpper : s ≤ τ x + ε / 2 := min_le_right _ _
      have hD : s ∈ dom x := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      have hAfter : flow x s ∈ C.chronoFuture A :=
        ⟨_, (hτ x).2, (hOrbit x).chronoLT_of_lt (hτ x).1 hD hs⟩
      have hNear := (continuous_subtype_val.tendsto x).eventually
        (eventually_mem_maximalIntegralCurveDomain_and_mem hv hb hD (C.isOpen_chronoFuture A) hAfter)
      filter_upwards [hNear] with y hy
      exact (hA.lt_of_mem_chronoFuture (hOrbit y) (hτ y).1 hy.1 (hτ y).2 hy.2).trans_le
        (min_le_left _ _)
  exact ⟨hTime, (continuousOn_maximalIntegralCurve hv hb).comp_continuous
    (hTime.prodMk continuous_subtype_val) fun x ↦ (hτ x).1⟩

/-- Achronal sections intersected by the same maximal timelike orbits are homeomorphic.
    Both maps take a point to the hit of the other section on its own orbit. -/
theorem hawking_penrose_homeomorph_achronal_orbit_sections
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    {A B : Set M} (hA : C.IsAchronal A) (hB : C.IsAchronal B)
    (hAB : ∀ x ∈ A, ∃ t ∈ dom x, flow x t ∈ B)
    (hBA : ∀ y ∈ B, ∃ t ∈ dom y, flow y t ∈ A) :
    ∃ e : A ≃ₜ B,
      (∀ x : A, ∃ t ∈ dom x, flow x t = e x) ∧
      (∀ y : B, ∃ t ∈ dom y, flow y t = e.symm y) := by
  classical
  have uniqueHit (K : Set M) (hK : C.IsAchronal K) (x : M) {s t : ℝ}
      (hs : s ∈ dom x) (ht : t ∈ dom x) (hsK : flow x s ∈ K) (htK : flow x t ∈ K) : s = t := by
    have hγ := ConeStructure.isTimelikeCurveOn_maximalIntegralCurve (C := C) hv hTimelike x
    rcases lt_trichotomy s t with hlt | heq | hgt
    · exact (hK _ hsK _ htK (hγ.chronoLT_of_lt hs ht hlt)).elim
    · exact heq
    · exact (hK _ htK _ hsK (hγ.chronoLT_of_lt ht hs hgt)).elim
  have hHitB (x : A) : ∃ t, t ∈ dom x ∧ flow x t ∈ B := hAB x x.2
  have hHitA (y : B) : ∃ t, t ∈ dom y ∧ flow y t ∈ A := hBA y y.2
  choose τ hτ using hHitB
  choose σ hσ using hHitA
  let toB (x : A) : B := ⟨flow x (τ x), (hτ x).2⟩
  let toA (y : B) : A := ⟨flow y (σ y), (hσ y).2⟩
  have hLeft : Function.LeftInverse toA toB := by
    intro x
    obtain ⟨hBackD, hBack⟩ := maximalIntegralCurve_maximalIntegralCurve_neg hv (hτ x).1
    have heq : σ (toB x) = -τ x :=
      uniqueHit A hA (toB x) (hσ (toB x)).1 hBackD (hσ (toB x)).2 (hBack.symm ▸ x.2)
    apply Subtype.ext
    change flow (toB x) (σ (toB x)) = x
    rw [heq]
    exact hBack
  have hRight : Function.RightInverse toA toB := by
    intro y
    obtain ⟨hBackD, hBack⟩ := maximalIntegralCurve_maximalIntegralCurve_neg hv (hσ y).1
    have heq : τ (toA y) = -σ y :=
      uniqueHit B hB (toA y) (hτ (toA y)).1 hBackD (hτ (toA y)).2 (hBack.symm ▸ y.2)
    apply Subtype.ext
    change flow (toA y) (τ (toA y)) = y
    rw [heq]
    exact hBack
  have hToB : Continuous toB :=
    (hawking_penrose_continuous_relative_hitting_time hv hb hTimelike hB hτ).2.subtype_mk _
  have hToA : Continuous toA :=
    (hawking_penrose_continuous_relative_hitting_time hv hb hTimelike hA hσ).2.subtype_mk _
  let e : A ≃ₜ B := ⟨⟨toB, toA, hLeft, hRight⟩, hToB, hToA⟩
  exact ⟨e, fun x ↦ ⟨τ x, (hτ x).1, rfl⟩, fun y ↦ ⟨σ y, (hσ y).1, rfl⟩⟩

variable [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]

/-- If the trapped horizon is empty or noncompact, a horismos orbit stays in the timelike
    development on its maximal future domain without a future endpoint. -/
theorem hawking_penrose_horismos_orbit_avoiding_horizon
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocal : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsCompact S)
    (hE : IsCompact (C.horismosFuture S)) (hEne : (C.horismosFuture S).Nonempty)
    (hHorizon : hawkingPenroseTimelikeHorizon C (C.horismosFuture S) = ∅ ∨
      ¬ IsCompact (hawkingPenroseTimelikeHorizon C (C.horismosFuture S))) :
    ∃ p ∈ C.horismosFuture S, C.IsTimelikeCurveOn (flow p) (dom p ∩ Ici 0) ∧
      IsFutureInextendibleOn (flow p) (dom p ∩ Ici 0) ∧
      MapsTo (flow p) (dom p ∩ Ici 0)
        (hawkingPenroseTimelikeFutureDevelopment C (C.horismosFuture S)) := by
  classical
  let K := C.horismosFuture S
  let F := hawkingPenroseTimelikeHorizon C K
  have hNonzero (x : M) : v x ≠ 0 := fun h ↦ C.timelike.blunt x (h ▸ hTimelike x)
  have hOrbit := ConeStructure.isTimelikeCurveOn_maximalIntegralCurve (C := C) hv hTimelike
  have hPastHit (y : M) (hy : y ∈ F) : ∃ t ∈ dom y, flow y t ∈ K := by
    let past := dom y ∩ Iic (0 : ℝ)
    have h0 := zero_mem_maximalIntegralCurveDomain v y
    have hTimelikePast : C.IsTimelikeCurveOn (flow y) past :=
      (hOrbit y).mono inter_subset_left
        ((ordConnected_maximalIntegralCurveDomain v y).inter ordConnected_Iic)
    have hPastInf : IsPastInextendibleOn (flow y) past :=
      (isPastInextendibleIn_inter_Iic h0).2
        (isPastInextendibleOn_maximalIntegralCurve hv hb hNonzero y)
    obtain ⟨e, η, hAt, hη, hInf, hTrack, _, _⟩ :=
      hawking_penrose_reparametrize_past_timelike_ray inter_subset_right
        ⟨h0, self_mem_Iic⟩ hTimelikePast hPastInf
    obtain ⟨t, ht, hK⟩ := hy.1 η hη hInf (hAt.trans (maximalIntegralCurve_zero v y))
    rw [hTrack ⟨t, ht⟩] at hK
    exact ⟨e ⟨t, ht⟩, (e ⟨t, ht⟩).2.1, hK⟩
  have hAvoiding : ∃ p ∈ K, ∀ t ∈ dom p, flow p t ∉ F := by
    rcases hHorizon with hEmpty | hNoncompact
    · obtain ⟨p, hp⟩ := hEne
      refine ⟨p, hp, fun _ _ h ↦ ?_⟩
      change _ ∈ hawkingPenroseTimelikeHorizon C (C.horismosFuture S) at h
      rw [hEmpty] at h
      exact h.elim
    · by_contra hNo
      have hEvery (p : M) (hp : p ∈ K) : ∃ t ∈ dom p, flow p t ∈ F := by
        by_contra hNone
        exact hNo ⟨p, hp, fun t ht hh ↦ hNone ⟨t, ht, hh⟩⟩
      have hKAchronal := C.isAchronal_horismosFuture hPlain S
      have hFAchronal := (hawking_penrose_timelike_horizon_closed_achronal hE.isClosed
        (hStrong.mono (subset_univ _))).2
      obtain ⟨e, _, _⟩ := hawking_penrose_homeomorph_achronal_orbit_sections hv hb hTimelike
        hKAchronal hFAchronal hEvery hPastHit
      letI : CompactSpace K := isCompact_iff_compactSpace.1 hE
      letI : CompactSpace F := e.compactSpace
      exact hNoncompact (isCompact_iff_compactSpace.2 inferInstance)
  obtain ⟨p, hp, hAvoid⟩ := hAvoiding
  have h0 : (0 : ℝ) ∈ dom p := zero_mem_maximalIntegralCurveDomain v p
  refine ⟨p, hp, (hOrbit p).mono inter_subset_left
    ((ordConnected_maximalIntegralCurveDomain v p).inter ordConnected_Ici),
    (isFutureInextendibleIn_inter_Ici h0).2 (isFutureInextendibleOn_maximalIntegralCurve hv hb hNonzero p),
    ?_⟩
  intro t ht
  rcases (mem_Ici.1 ht.2).eq_or_lt with hEq | hPos
  · rw [← hEq, maximalIntegralCurve_zero]
    intro η _ _ hAt
    exact ⟨0, self_mem_Iic, hAt.symm ▸ hp⟩
  by_contra hOutside
  let δ (u : ℝ) := flow p (t * u + 0)
  have hMap (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : t * u + 0 ∈ dom p :=
    (ordConnected_maximalIntegralCurveDomain v p).out h0 ht.1
      ⟨by simpa only [add_zero] using mul_nonneg hPos.le hu.1,
        by simpa only [add_zero, mul_one] using mul_le_mul_of_nonneg_left hu.2 hPos.le⟩
  have hδ : C.IsTimelikeCurveOn δ (Icc 0 1) :=
    ((hOrbit p).comp_mul_add_of_pos hPos 0).mono (fun u hu ↦ hMap u hu) ordConnected_Icc
  have hFrom : δ 0 ∈ K := by simpa only [δ, mul_zero, zero_add, maximalIntegralCurve_zero] using hp
  have hTo : δ 1 ∉ hawkingPenroseTimelikeFutureDevelopment C K := by
    simpa only [δ, mul_one, add_zero] using hOutside
  obtain ⟨u, hu, hHit, _⟩ := hawking_penrose_last_exit_on_timelike_horizon
    hClosed hPlain hStrong hLocal hS hE hδ hFrom hTo
  exact hAvoid (t * u + 0) (hMap u ⟨hu.1, hu.2.le⟩) hHit

end Coelestis.GeneralRelativity
