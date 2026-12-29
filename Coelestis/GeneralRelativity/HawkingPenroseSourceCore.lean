import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Projection
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.Ladder
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.LimitCurve

/-!
# GR-14 · Chronological-minimal reduction of a compact source

A compact source can be replaced by its points with no chronological
predecessor in the source. In strong causality a descending chronological
chain in a compact set converges if it has a cluster point. Local causal
path compactness relates the limit to the chain, and choosing each step
to cover at least half the supremal distance to a predecessor forces the
limit to be chronological-minimal. The source and the reduced achronal
set then have equal causal futures, chronological futures, and horismos.

This is the compact-source reduction of Minguzzi, arXiv:1709.06494,
Proposition 2.29. Local compactness of limiting paths is used inside a
single neighborhood. Ambient causal closedness and global hyperbolicity
are unnecessary.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [TopologicalSpace.MetrizableSpace M]
  {C : ConeStructure I M}

/-- Reduce a nonempty compact source to its compact achronal
    chronological-minimal subset while preserving both futures and their difference. -/
theorem hawking_penrose_compact_source_chronological_core
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M)) (hChronology : C.IsChronological)
    {S : Set M} (hS : IsCompact S) (hNonempty : S.Nonempty) :
    let A := S \ C.chronoFuture S
    IsCompact A ∧ A.Nonempty ∧ C.IsAchronal A ∧
      C.causalFuture A = C.causalFuture S ∧
      C.chronoFuture A = C.chronoFuture S ∧ C.horismosFuture A = C.horismosFuture S := by
  classical
  let _ := TopologicalSpace.metrizableSpaceMetric M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let A := S \ C.chronoFuture S
  have hAS : A ⊆ S := diff_subset
  have hMinimal (p : M) (hp : p ∈ S) : ∃ a ∈ A, C.CausalLE a p := by
    by_contra hNo
    let B := {y : M | y ∈ S ∧ C.CausalLE y p}
    let gaps (y : M) := {d : ℝ | ∃ x ∈ S, C.ChronoLT x y ∧ dist x y = d}
    have hPredecessor (y : B) : ∃ x ∈ S, C.ChronoLT x y.1 := by
      by_contra hNone
      exact hNo ⟨y.1, ⟨y.2.1, hNone⟩, y.2.2⟩
    have hBdd (y : M) : BddAbove (gaps y) := by
      have hSub : gaps y ⊆ (fun x : M ↦ dist x y) '' S := by
        rintro _ ⟨x, hx, _, rfl⟩
        exact ⟨x, hx, rfl⟩
      exact ((hS.image (continuous_id.dist continuous_const :
        Continuous fun x : M ↦ dist x y)).bddAbove).mono hSub
    have hChoose (y : B) : ∃ x ∈ S, C.ChronoLT x y.1 ∧
        sSup (gaps y.1) / 2 < dist x y.1 := by
      obtain ⟨x, hx, hxy⟩ := hPredecessor y
      have hGap : dist x y.1 ∈ gaps y.1 := ⟨x, hx, hxy, rfl⟩
      have hGapPos : 0 < dist x y.1 := dist_pos.2 fun he ↦ hChronology _ (he ▸ hxy)
      have hSupPos := hGapPos.trans_le (le_csSup (hBdd y.1) hGap)
      obtain ⟨d, ⟨w, hw, hwy, rfl⟩, hd⟩ :=
        exists_lt_of_lt_csSup ⟨_, hGap⟩ (by linarith : sSup (gaps y.1) / 2 < sSup (gaps y.1))
      exact ⟨w, hw, hwy, hd⟩
    choose next hNextS hNextChrono hHalf using hChoose
    let advance (y : B) : B :=
      ⟨next y, hNextS y, (hNextChrono y).causalLE.trans y.2.2⟩
    let chain (n : ℕ) : B := advance^[n] ⟨p, hp, C.causalLE_refl p⟩
    have hSucc (n : ℕ) : chain (n + 1) = advance (chain n) := Function.iterate_succ_apply' _ _ _
    have hStep (n : ℕ) : C.ChronoLT (chain (n + 1)).1 (chain n).1 := by
      rw [hSucc]
      exact hNextChrono (chain n)
    have hOrder {i j : ℕ} (hij : i ≤ j) : C.CausalLE (chain j).1 (chain i).1 := by
      induction j, hij using Nat.le_induction with
      | base => exact C.causalLE_refl _
      | succ j _ ih => exact (hStep j).causalLE.trans ih
    obtain ⟨z, hzS, φ, hφ, hφLim⟩ := hS.tendsto_subseq (fun n ↦ (chain n).2.1)
    have hzStrong := hStrong z (mem_univ z)
    have hLim : Tendsto (fun n ↦ (chain n).1) atTop (𝓝 z) := by
      refine tendsto_def.2 ?_
      intro U hU
      obtain ⟨V, hV, _, hBetween⟩ := C.isStronglyCausalAt_iff_causalLE.1 hzStrong U hU
      have hVisits : ∀ᶠ k in atTop, (chain (φ k)).1 ∈ V := hφLim.eventually hV
      obtain ⟨k₀, hk₀⟩ := hVisits.exists
      filter_upwards [eventually_ge_atTop (φ k₀)] with n hn
      obtain ⟨k, hnk, hk⟩ := ((tendsto_atTop.1 hφ.tendsto_atTop n).and hVisits).exists
      exact hBetween _ hk _ _ hk₀ (hOrder hnk) (hOrder hn)
    have hzPast : C.CausalLE z p := by
      obtain ⟨K, hK, hzInt, _⟩ := exists_compact_subset isOpen_univ (mem_univ z)
      obtain ⟨V, hV, _, hCurves⟩ := C.isStronglyCausalAt_iff.1 hzStrong K
        (isOpen_interior.mem_nhds hzInt |> fun h ↦ mem_of_superset h interior_subset)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hLim.eventually hV)
      by_cases hEq : z = (chain N₀).1
      · rw [hEq]
        exact (chain N₀).2.2
      have hPath (n : ℕ) : ∃ c : C(unitInterval, M), C.IsCausalPath c ∧
          c 0 = (chain (N₀ + n + 1)).1 ∧ c 1 = (chain N₀).1 ∧ ∀ t, c t ∈ K := by
        have hChrono := ConeStructure.ChronoLT.trans_causalLE hPlain (hStep (N₀ + n))
          (hOrder (Nat.le_add_right N₀ n))
        obtain ⟨c, hc, hFrom, hTo⟩ := C.causalPrec_iff_exists_isCausalPath.1 hChrono.causalPrec
        have hc' : C.IsCausalCurveOn (Set.IccExtend (zero_le_one' ℝ) c) (Icc 0 1) := hc
        have hMaps := hCurves _ hc'
          (by rw [IccExtend_of_mem _ _ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)]
              change c 0 ∈ V
              rw [hFrom]
              exact hN₀ _ (by omega))
          (by rw [IccExtend_of_mem _ _ (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)]
              change c 1 ∈ V
              rw [hTo]
              exact hN₀ _ le_rfl)
        refine ⟨c, hc, hFrom, hTo, fun t ↦ ?_⟩
        have ht := hMaps t.2
        rwa [IccExtend_of_mem _ _ t.2] at ht
      choose c hc hcFrom hcTo hcK using hPath
      have hStart : Tendsto (fun n ↦ c n 0) atTop (𝓝 z) := by
        have hShift : Tendsto (fun n : ℕ ↦ N₀ + n + 1) atTop atTop :=
          tendsto_atTop.2 fun b ↦ (eventually_ge_atTop b).mono fun n hn ↦ by omega
        simpa only [hcFrom, Function.comp_def] using hLim.comp hShift
      have hEnd : Tendsto (fun n ↦ c n 1) atTop (𝓝 (chain N₀).1) := by
        simpa only [hcTo] using tendsto_const_nhds (x := (chain N₀).1)
      obtain ⟨_, _, Γ, _, _, hΓ, hFrom, hTo, _⟩ := C.exists_tendsto_isCausalPath hClosed
        hK (hStrong.mono (subset_univ _)) hc hcK hStart hEnd hEq
      have hToChain : C.CausalPrec z (chain N₀).1 :=
        C.causalPrec_iff_exists_isCausalPath.2 ⟨Γ, hΓ, hFrom, hTo⟩
      exact hToChain.causalLE.trans (chain N₀).2.2
    obtain ⟨w, hwS, hwz⟩ := hPredecessor ⟨z, hzS, hzPast⟩
    have hVisit : ∀ᶠ n in atTop, C.ChronoLT w (chain n).1 :=
      (hLim.eventually ((C.isOpen_chronoFuture {w}).mem_nhds (C.mem_chronoFuture_singleton.2 hwz))).mono
        fun _ hw ↦ C.mem_chronoFuture_singleton.1 hw
    have hBound : (fun n ↦ dist w (chain n).1) ≤ᶠ[atTop]
        (fun n ↦ 2 * dist (chain (n + 1)).1 (chain n).1) := by
      filter_upwards [hVisit] with n hn
      have hle := le_csSup (hBdd (chain n).1) (show dist w (chain n).1 ∈ gaps (chain n).1
        from ⟨w, hwS, hn, rfl⟩)
      have hHalf' := hHalf (chain n)
      rw [hSucc]
      change dist w (chain n).1 ≤ 2 * dist (next (chain n)) (chain n).1
      linarith
    have hVanishing : Tendsto (fun n ↦ 2 * dist (chain (n + 1)).1 (chain n).1) atTop (𝓝 0) := by
      have hTail := hLim.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, dist_self, mul_zero] using (hTail.dist hLim).const_mul 2
    have hImpossible := le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hLim) hVanishing hBound
    exact (dist_pos.2 (fun h ↦ hChronology _ (h ▸ hwz))).not_ge hImpossible
  have hAchronal : C.IsAchronal A := fun p hp q hq h ↦ hq.2 ⟨p, hp.1, h⟩
  have hCause : C.causalFuture A = C.causalFuture S := by
    refine Subset.antisymm (C.causalFuture_mono hAS) ?_
    rintro x ⟨p, hp, hpx⟩
    obtain ⟨a, ha, hap⟩ := hMinimal p hp
    exact ⟨a, ha, hap.trans hpx⟩
  have hChrono : C.chronoFuture A = C.chronoFuture S := by
    refine Subset.antisymm (C.chronoFuture_mono hAS) ?_
    rintro x ⟨p, hp, hpx⟩
    obtain ⟨a, ha, hap⟩ := hMinimal p hp
    exact ⟨a, ha, ConeStructure.CausalLE.trans_chronoLT hPlain hap hpx⟩
  obtain ⟨a, ha, hMin⟩ := hS.exists_forall_not_chronoLT hNonempty hChronology
  have haA : a ∈ A := ⟨ha, fun ⟨b, hb, h⟩ ↦ hMin b hb h⟩
  refine ⟨hS.diff (C.isOpen_chronoFuture S), ⟨a, haA⟩, hAchronal, hCause, hChrono, ?_⟩
  unfold ConeStructure.horismosFuture
  rw [hCause, hChrono]

end Coelestis.GeneralRelativity
