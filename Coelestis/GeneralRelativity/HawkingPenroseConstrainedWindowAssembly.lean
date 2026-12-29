import Coelestis.GeneralRelativity.HawkingPenroseConstrainedMaximizers
import Coelestis.GeneralRelativity.HawkingPenroseWindowLengthLimits

/-!
# GR-14 · Constrained maximizing paths through the causal bottleneck

Choose a compact exhaustion whose interiors eventually contain each
fixed compact set. For each escaping endpoint pair choose an exhaustion
member containing both its index-level compact set and the image of one
joining causal path. Maximization within that member preserves the
required crossing of the compact bottleneck. After discarding a finite
prefix, the crossings are interior to every path.

The synchronized limit through the interior marks has no endpoints.
The finite-window length comparison makes it an ambient maximizing
causal line.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap PseudoRiemannian PseudoInnerProductSpace
open scoped Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [SigmaCompactSpace M] [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "cones" => TimeOrientation.coneStructure o
local notation "lengthOf[" c "]" => ENNReal.ofReal (lorentzianLength I (Set.IccExtend zero_le_one c) 0 1)

/-- A compact causal bottleneck yields a marked maximizing sequence for compact constraints
    whose interiors eventually contain every fixed compact set. -/
theorem hawking_penrose_constrained_maximizers_through_compact_bottleneck
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {K : Set M} (hK : IsCompact K) {p q : ℕ → M}
    (hChrono : ∀ n, (cones).ChronoLT (p n) (q n))
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L)
    (hCross : ∀ (n : ℕ) (δ : ℝ → M), (cones).IsCausalCurveOn δ (Icc 0 1) →
        δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K) :
    ∃ (N : ℕ) (D : ℕ → Set M) (c : ℕ → C(unitInterval, M)) (mark : ℕ → unitInterval),
      (∀ n, IsCompact (D n)) ∧
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, L ⊆ interior (D n)) ∧
      (∀ n, (cones).IsCausalPath (c n) ∧ c n 0 = p (n + N) ∧ c n 1 = q (n + N) ∧
        (∀ t, c n t ∈ D n) ∧ lengthOf[c n] =
          hawkingPenroseConstrainedTimeSeparation o (D n) (p (n + N)) (q (n + N))) ∧
      ∀ n, (0 : ℝ) < mark n ∧ (mark n : ℝ) < 1 ∧ c n (mark n) ∈ K := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let exhaustion := CompactExhaustion.choice M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hEscape K hK)
  have hJoin (n : ℕ) : ∃ c : C(unitInterval, M), (cones).IsCausalPath c ∧
      c 0 = p (n + N) ∧ c 1 = q (n + N) :=
    (cones).causalPrec_iff_exists_isCausalPath.1 (hChrono (n + N)).causalPrec
  choose witness hWitness hWitness0 hWitness1 using hJoin
  have hChooseD (n : ℕ) : ∃ d : ℕ, range (witness n) ⊆ exhaustion d :=
    exhaustion.exists_superset_of_isCompact (isCompact_range (witness n).continuous)
  choose d hd using hChooseD
  let D (n : ℕ) := exhaustion (max n (d n))
  have hD (n : ℕ) : IsCompact (D n) := exhaustion.isCompact _
  have hEventually (L : Set M) (hL : IsCompact L) : ∀ᶠ n in atTop, L ⊆ interior (D n) := by
    obtain ⟨k, hk⟩ := exhaustion.exists_superset_of_isCompact hL
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    exact hk.trans (exhaustion.subset_interior ((Nat.lt_succ_self k).trans_le
      (hn.trans (le_max_left n (d n)))))
  have hMax (n : ℕ) : ∃ c : C(unitInterval, M), (cones).IsCausalPath c ∧
      c 0 = p (n + N) ∧ c 1 = q (n + N) ∧ (∀ t, c t ∈ D n) ∧ lengthOf[c] =
        hawkingPenroseConstrainedTimeSeparation o (D n) (p (n + N)) (q (n + N)) := by
    have hNoImprisonment (γ : ℝ → M) (hγ : (cones).IsCausalCurveOn γ (Ici 0))
        (hInf : IsFutureInextendibleOn γ (Ici 0)) : ¬ MapsTo γ (Ici 0) (D n) := by
      intro hMaps
      obtain ⟨t, ht⟩ := (ConeStructure.IsStronglyCausalOn.eventually_notMem (hD n)
        (hStrong.mono (subset_univ _)) hγ hInf).exists
      exact ht (hMaps t.2)
    have hDistinct : p (n + N) ≠ q (n + N) := fun he ↦
      hStrong.isCausal.isChronological _ (he ▸ hChrono (n + N))
    obtain ⟨c, hc, hFrom, hTo, hImage, he, _⟩ := hawking_penrose_compact_constrained_maximizer o
      (hD n) hNoImprisonment hDistinct ⟨witness n, hWitness n, hWitness0 n, hWitness1 n,
        fun t ↦ exhaustion.subset (le_max_right n (d n)) (hd n (mem_range_self t))⟩
    exact ⟨c, hc, hFrom, hTo, hImage, he⟩
  choose c hc using hMax
  have hMarks (n : ℕ) : ∃ t : unitInterval, (0 : ℝ) < t ∧ (t : ℝ) < 1 ∧ c n t ∈ K := by
    have hFrom : Set.IccExtend zero_le_one (c n) 0 = p (n + N) :=
      (IccExtend_val _ _ 0).trans (hc n).2.1
    have hTo : Set.IccExtend zero_le_one (c n) 1 = q (n + N) :=
      (IccExtend_val _ _ 1).trans (hc n).2.2.1
    obtain ⟨t, ht, hHit⟩ := hCross (n + N) _ (hc n).1 hFrom hTo
    have hEnds := hN (n + N) (Nat.le_add_left N n)
    have ht₀ : 0 < t := lt_of_le_of_ne ht.1 fun h ↦ hEnds.1 (hFrom ▸ (h.symm ▸ hHit))
    have ht₁ : t < 1 := lt_of_le_of_ne ht.2 fun h ↦ hEnds.2 (hTo ▸ (h ▸ hHit))
    rw [IccExtend_of_mem zero_le_one (c n) ht] at hHit
    exact ⟨⟨t, ht⟩, ht₀, ht₁, hHit⟩
  choose mark hMark using hMarks
  exact ⟨N, D, c, mark, hD, hEventually, hc, hMark⟩

/-- The compact causal bottleneck supplies a two-sided inextendible causal limit whose
    every finite segment realizes the ambient time separation. -/
theorem hawking_penrose_maximizing_line_through_compact_bottleneck
    [TopologicalSpace.MetrizableSpace M] (hClosed : (cones).IsClosedConeBundle) (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {K : Set M} (hK : IsCompact K) {p q : ℕ → M}
    (hChrono : ∀ n, (cones).ChronoLT (p n) (q n))
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L)
    (hCross : ∀ (n : ℕ) (δ : ℝ → M), (cones).IsCausalCurveOn δ (Icc 0 1) →
        δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K) :
    ∃ Γ : C(ℝ, M), Γ 0 ∈ K ∧ (cones).IsCausalCurveOn Γ univ ∧
      IsPastInextendibleOn Γ univ ∧ IsFutureInextendibleOn Γ univ ∧
      ∀ a b : ℝ, a ≤ b →
        ENNReal.ofReal (lorentzianLength I Γ a b) = o.timeSeparation (Γ a) (Γ b) := by
  obtain ⟨N, D, c, mark, _, hExhaust, hc, hMark⟩ :=
    hawking_penrose_constrained_maximizers_through_compact_bottleneck o
      hStrong hK hChrono hEscape hCross
  have hPaths (n : ℕ) : (cones).IsCausalPath (c n) := (hc n).1
  have hEscapes (L : Set M) (hL : IsCompact L) :
      ∀ᶠ n in atTop, c n 0 ∉ L ∧ c n 1 ∉ L := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hEscape L hL)
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [(hc n).2.1, (hc n).2.2.1]
    exact hm (n + N) (hn.trans (Nat.le_add_right n N))
  obtain ⟨φ, x, θ, Γ, hφ, hx, hAt, hΓ, hPast, hFuture, hθ, hConv⟩ :=
    hawking_penrose_joined_escaping_path_limit hClosed hK hPaths mark
      (fun n ↦ ⟨(hMark n).1, (hMark n).2.1⟩) (fun n ↦ (hMark n).2.2) hEscapes
  refine ⟨Γ, hAt.symm ▸ hx, hΓ, hPast, hFuture, ?_⟩
  apply hawking_penrose_all_windows_maximize_in_ambient_limit
    o hPlain hStrong (D := D ∘ φ) _ (fun n ↦ hPaths (φ n)) _ _ (fun n ↦ (hθ n).1) hΓ hConv
  · intro L hL
    exact hφ.tendsto_atTop.eventually ((hExhaust L hL).mono fun _ h ↦ h.trans interior_subset)
  · exact fun n t ↦ (hc (φ n)).2.2.2.1 t
  · intro n
    rw [(hc (φ n)).2.1, (hc (φ n)).2.2.1]
    exact (hc (φ n)).2.2.2.2

end Coelestis.GeneralRelativity
