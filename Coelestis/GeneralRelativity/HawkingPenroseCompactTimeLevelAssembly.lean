import Coelestis.GeneralRelativity.HawkingPenroseCompactLevel
import Coelestis.GeneralRelativity.HawkingPenroseConstrainedWindowAssembly
import Coelestis.GeneralRelativity.HawkingPenroseAffineLine
import Coelestis.GeneralRelativity.HawkingPenroseGenericTensor

/-!
# GR-45 · Geodesic incompleteness from a compact time level

Let a continuous real-valued coordinate have a compact zero level. Suppose
a continuous chronologically ordered axis realizes every value of the
coordinate. On a boundaryless, metrizable, sigma-compact C³ manifold with
a C² Lorentzian metric, chronology, causal Ricci convergence and the
classical generic tensor condition then imply the existence of a
future-directed causal initial vector whose maximal affine geodesic is
incomplete.

If all future-directed causal initial vectors were complete, focusing
would upgrade chronology to strong causality. The compact time level
would separate escaping endpoints, and compactly constrained maximizers
would yield a two-sided ambient maximizing causal line. Affine rigidity
and intrinsic causal focusing exclude that complete line.

Vendor geometry comes from or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  (o : TimeOrientation I M)

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o

/-- A compact zero level of a continuous coordinate on a chronologically
    ordered, normalized axis forces actual causal geodesic incompleteness
    under chronology, convergence and the classical generic condition. -/
theorem hawking_penrose_incomplete_of_lorentzian_compact_time_level
    {time : M → ℝ} (hTime : Continuous time)
    (axis : ℝ → M) (hAxis : Continuous axis) (hCoordinate : ∀ t, time (axis t) = t)
    (hOrdered : ∀ s t, s < t → (cones).ChronoLT (axis s) (axis t))
    (hCompact : IsCompact (time ⁻¹' {0}))
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           let k := (velocity I γ t).2
           hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  by_contra hNo
  have hComplete (v : TangentBundle I M) (hv : v.2 ∈ (cones).cone v.proj) :
      (Dg).geodesicDomain v = univ := by
    by_contra h
    exact hNo ⟨v, hv, h⟩
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hScreen (v : TangentBundle I M) (hv : v.2 ∈ (cones).cone v.proj)
      (hDomain : (Dg).geodesicDomain v = univ) :
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0 := by
    obtain ⟨t, ht⟩ := hGeneric v hv hDomain
    let γ := (Dg).maximalGeodesic v
    let k : TangentSpace I (γ t) := (velocity I γ t).2
    have hTensor : hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0 := ht
    have hk : k ≠ 0 := fun hZero ↦ hTensor (by
      funext a b c d
      simp only [hawkingPenroseGenericTensor, hZero, pseudoInner_zero_left, zero_mul,
        sub_self, zero_div, Pi.zero_apply])
    exact ⟨t, (hawking_penrose_genericTensor_ne_zero_iff_screenCurvature Dg
      hcov.isPseudoMetricCompatible hk).mp hTensor⟩
  have hStrong := hawking_penrose_strong_causality_of_chronology_complete o hcov
    hChronology hComplete hRicci hScreen
  let K : Set M := time ⁻¹' {0}
  have hBottleneck : CompactTimeBottleneck (cones).ChronoLT K :=
    hawking_penrose_compact_time_bottleneck hTime axis hAxis hCoordinate hOrdered hCompact
  obtain ⟨hK, p, q, hChrono, hEscape, _, hPathCross⟩ := hBottleneck
  have hCross (n : ℕ) (δ : ℝ → M) (hCausal : (cones).IsCausalCurveOn δ (Icc 0 1))
      (hFrom : δ 0 = p n) (hTo : δ 1 = q n) : ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K := by
    let path : Path (p n) (q n) := Path.ofLine hCausal.continuousOn hFrom hTo
    obtain ⟨t, ht⟩ := hPathCross n path
    exact ⟨(t : ℝ), t.2, ht⟩
  obtain ⟨γ, _, hγ, hPast, hFuture, hMax⟩ :=
    hawking_penrose_maximizing_line_through_compact_bottleneck
      o o.isClosedConeBundle_coneStructure o.isCausallyPlain_coneStructure
      hStrong hK hChrono hEscape hCross
  obtain ⟨v, _, hv, hDomain, _, _, _, _, _, hAffineMax⟩ :=
    hawking_penrose_affine_of_maximizing_causal_line o hcov
      hStrong.isCausal hComplete hγ hPast hFuture hMax
  let Γ := (Dg).maximalGeodesic v
  have hNontrivial : ((Dg).geodesicDomain v).Nontrivial := by
    rw [hDomain]
    exact ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩
  obtain ⟨hLine, hInitial⟩ := (Dg).isGeodesicOn_maximalGeodesic v hNontrivial
  rw [hDomain] at hLine hInitial
  have hAtZero : (velocityWithin I Γ univ 0).2 ∈ (cones).cone (Γ 0) :=
    (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) hInitial).mpr hv
  letI : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
  have hFutureΓ (t : ℝ) : (velocity I Γ t).2 ∈ (cones).cone (Γ t) := by
    have hAt := hLine.isParallelOn_velocityWithin.mem_cone hcov.isPseudoMetricCompatible
      ordConnected_univ (hLine.contMDiffOn_one uniqueDiffOn_univ) (mem_univ 0) (mem_univ t) hAtZero
    change (velocityWithin I Γ univ t).2 ∈ (cones).cone (Γ t) at hAt
    have he := congrFun (velocityWithin_univ (I := I) Γ) t
    exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) he).mp hAt
  have hRicciΓ (t : ℝ) : 0 ≤ (Dg).ricci (Γ t) (velocity I Γ t).2 (velocity I Γ t).2 := by
    obtain ⟨_, -, hCausal⟩ := o.mem_coneStructure_cone.mp (hFutureΓ t)
    exact hRicci _ _ hCausal.1
  apply hawking_penrose_no_symmetric_maximizing_windows_under_focusing hcov Γ
    hLine hFutureΓ hRicciΓ (hScreen v hv hDomain)
  intro n
  have hNonnegative : 0 ≤ (n + 1 : ℝ) := by positivity
  exact hAffineMax _ _ ((neg_nonpos.mpr hNonnegative).trans hNonnegative)

end Coelestis.GeneralRelativity
