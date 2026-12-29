import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.MaximalCausalCurve
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit

/-!
# GR-14 · Maximizers among causal paths in a fixed compact set

The proper-time supremum is taken only over causal paths whose images
stay in a prescribed compact subset of the ambient spacetime. If that
set cannot imprison a future-inextendible causal ray, the pinned
two-ended limit theorem gives a finite path between distinct limiting
endpoints. Evaluating the
limit at each parameter preserves the compact constraint, and the
vendored upper semicontinuity of length gives attainment and finiteness.

A separate replacement lemma shows that every interval of a constrained
maximizer maximizes against competitors with the same endpoints that
stay in the same compact set. These are the finite maximizer steps in
Minguzzi, arXiv:1709.06494, Theorem 2.70. The compact set is a path
constraint in the ambient manifold, without a global-hyperbolicity
assumption on any induced spacetime.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. The length bound in
`MaximalCausalCurve.lean` is adapted to a fixed compact path constraint.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap PseudoRiemannian PseudoInnerProductSpace
open scoped Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "cones" => TimeOrientation.coneStructure o
local notation "lengthOf[" c "]" => ENNReal.ofReal (lorentzianLength I (ContinuousMap.IccExtend zero_le_one c) 0 1)

/-- Supremal proper time of ambient causal paths with image in the prescribed compact constraint. -/
noncomputable def hawkingPenroseConstrainedTimeSeparation (K : Set M) (p q : M) : ℝ≥0∞ :=
  sSup {r | ∃ c : C(unitInterval, M), (cones).IsCausalPath c ∧
    c 0 = p ∧ c 1 = q ∧ (∀ u, c u ∈ K) ∧ lengthOf[c] = r}

/-- A sequence of constrained paths carrying converging length bounds has a constrained
    limit path realizing at least the limiting bound when its limiting endpoints are distinct. -/
theorem hawking_penrose_compact_path_limit_length_bound
    {K : Set M} (hK : IsCompact K)
    (hNoImprisonment : ∀ γ : ℝ → M, (cones).IsCausalCurveOn γ (Ici 0) →
      IsFutureInextendibleOn γ (Ici 0) → ¬ MapsTo γ (Ici 0) K)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (cones).IsCausalPath (c n))
    (hImage : ∀ n t, c n t ∈ K)
    {p q : M} (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p))
    (hq : Tendsto (fun n ↦ c n 1) atTop (𝓝 q)) (hDistinct : p ≠ q)
    {u : ℕ → ℝ≥0∞} {r : ℝ≥0∞} (hu : Tendsto u atTop (𝓝 r))
    (hLength : ∀ n, u n ≤ lengthOf[c n]) :
    ∃ Γ : C(unitInterval, M), (cones).IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      (∀ t, Γ t ∈ K) ∧ r ≤ lengthOf[Γ] := by
  have hFinite :
      ∃ (φ : ℕ → ℕ) (σ : ℕ → C(unitInterval, unitInterval)) (Γ : C(unitInterval, M)),
        StrictMono φ ∧ (∀ n, StrictMono (σ n) ∧ σ n 0 = 0 ∧ σ n 1 = 1) ∧
        (cones).IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
        Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
    rcases (cones).exists_tendsto_isCausalPath_or o.isClosedConeBundle_coneStructure hc hp hq hDistinct
      with hPath | hRays
    · exact hPath
    · obtain ⟨φ, σ, _, future, _, _, _, hFuture, hInf, _, _, _, _, hConv, _, _⟩ := hRays
      refine (hNoImprisonment (IciExtend future) hFuture hInf ?_).elim
      intro t ht
      rw [IciExtend_of_mem future ht]
      have hAt : Tendsto (fun n ↦ c (φ n) (σ n ⟨t, ht⟩)) atTop (𝓝 (future ⟨t, ht⟩)) := by
        simpa only [Function.comp_def, ContinuousMap.comp_apply] using
          ((continuous_eval_const ⟨t, ht⟩).tendsto future).comp hConv
      exact hK.isClosed.mem_of_tendsto hAt (Eventually.of_forall fun n ↦ hImage (φ n) (σ n ⟨t, ht⟩))
  obtain ⟨φ, σ, Γ, hφ, hσ, hΓ, hFrom, hTo, hConv⟩ := hFinite
  have hΓK (t : unitInterval) : Γ t ∈ K := by
    have hAt : Tendsto (fun n ↦ c (φ n) (σ n t)) atTop (𝓝 (Γ t)) := by
      simpa only [Function.comp_def, ContinuousMap.comp_apply] using
        ((continuous_eval_const t).tendsto Γ).comp hConv
    exact hK.isClosed.mem_of_tendsto hAt (Eventually.of_forall fun n ↦ hImage (φ n) (σ n t))
  refine ⟨Γ, hΓ, hFrom, hTo, hΓK, ?_⟩
  let d := lorentzianLength I (ContinuousMap.IccExtend zero_le_one Γ) 0 1
  refine ge_of_tendsto (ENNReal.continuous_ofReal.continuousWithinAt
    (s := Ioi d) (x := d)) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  refine le_of_tendsto (hu.comp hφ.tendsto_atTop) ?_
  have hUpper := o.eventually_lorentzianLength_lt_of_tendsto (fun i ↦ hc (φ i))
    (fun i ↦ ⟨(hσ i).1.monotone, (hσ i).2⟩) hΓ hConv (r := b) hb
  exact hUpper.mono fun i hi ↦ (hLength (φ i)).trans (ENNReal.ofReal_le_ofReal hi.le)

/-- A nonempty family of ambient causal paths with distinct fixed endpoints and image in a
    compact set without imprisoned future causal rays attains a finite constrained time separation. -/
theorem hawking_penrose_compact_constrained_maximizer
    {K : Set M} (hK : IsCompact K)
    (hNoImprisonment : ∀ γ : ℝ → M, (cones).IsCausalCurveOn γ (Ici 0) →
      IsFutureInextendibleOn γ (Ici 0) → ¬ MapsTo γ (Ici 0) K)
    {p q : M} (hDistinct : p ≠ q)
    (hExists : ∃ c : C(unitInterval, M), (cones).IsCausalPath c ∧
      c 0 = p ∧ c 1 = q ∧ ∀ t, c t ∈ K) :
    ∃ Γ : C(unitInterval, M), (cones).IsCausalPath Γ ∧ Γ 0 = p ∧ Γ 1 = q ∧
      (∀ t, Γ t ∈ K) ∧ lengthOf[Γ] = hawkingPenroseConstrainedTimeSeparation o K p q ∧
        hawkingPenroseConstrainedTimeSeparation o K p q < ⊤ := by
  classical
  let attainable := {r : ℝ≥0∞ | ∃ c : C(unitInterval, M), (cones).IsCausalPath c ∧
    c 0 = p ∧ c 1 = q ∧ (∀ t, c t ∈ K) ∧ lengthOf[c] = r}
  have hNonempty : attainable.Nonempty := by
    obtain ⟨c, hc, hFrom, hTo, hImage⟩ := hExists
    exact ⟨_, c, hc, hFrom, hTo, hImage, rfl⟩
  obtain ⟨u, _, hu, hMem⟩ := exists_seq_tendsto_sSup hNonempty (OrderTop.bddAbove attainable)
  choose c hc hFrom hTo hImage hLength using hMem
  obtain ⟨Γ, hΓ, hΓ0, hΓ1, hΓK, hAttained⟩ := hawking_penrose_compact_path_limit_length_bound
    o hK hNoImprisonment hc hImage
    (tendsto_const_nhds.congr fun n ↦ (hFrom n).symm)
    (tendsto_const_nhds.congr fun n ↦ (hTo n).symm) hDistinct hu
    (fun n ↦ (hLength n).ge)
  have hEq : lengthOf[Γ] = hawkingPenroseConstrainedTimeSeparation o K p q :=
    le_antisymm (le_sSup ⟨Γ, hΓ, hΓ0, hΓ1, hΓK, rfl⟩) hAttained
  exact ⟨Γ, hΓ, hΓ0, hΓ1, hΓK, hEq, hEq ▸ ENNReal.ofReal_lt_top⟩

/-- A constrained maximizer remains maximizing on each closed subinterval,
    against replacements with fixed endpoints and image in the same constraint. -/
theorem hawking_penrose_constrained_maximizer_subwindow
    {K : Set M} {γ δ : ℝ → M} {a b s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (hγ : (cones).IsCausalCurveOn γ (Icc a b)) (hγK : MapsTo γ (Icc a b) K)
    (hMax : ∀ ζ : ℝ → M, (cones).IsCausalCurveOn ζ (Icc a b) →
      MapsTo ζ (Icc a b) K → ζ a = γ a → ζ b = γ b →
      lorentzianLength I ζ a b ≤ lorentzianLength I γ a b)
    (hδ : (cones).IsCausalCurveOn δ (Icc s t)) (hδK : MapsTo δ (Icc s t) K)
    (hFrom : δ s = γ s) (hTo : δ t = γ t) :
    lorentzianLength I δ s t ≤ lorentzianLength I γ s t := by
  classical
  let splice := (Iic s).piecewise γ δ
  let ζ := (Iic t).piecewise splice γ
  have hgs : EqOn γ splice (Icc a s) :=
    fun _ hu ↦ (piecewise_eq_of_mem _ _ _ hu.2).symm
  have hds : EqOn δ splice (Icc s t) :=
    (eqOn_piecewise_Iic hFrom.symm).mono fun _ hu ↦ hu.1
  have hstJoin : splice t = γ t := (hds ⟨hst, le_rfl⟩).symm.trans hTo
  have hsz : EqOn splice ζ (Icc a t) :=
    fun _ hu ↦ (piecewise_eq_of_mem _ _ _ hu.2).symm
  have hgz : EqOn γ ζ (Icc t b) :=
    (eqOn_piecewise_Iic hstJoin).mono fun _ hu ↦ hu.1
  have hFirst := hgs.trans (hsz.mono (Icc_subset_Icc_right hst))
  have hMiddle := hds.trans (hsz.mono (Icc_subset_Icc_left has))
  have hζLeft : (cones).IsCausalCurveOn ζ (Icc a t) :=
    ((hγ.mono (Icc_subset_Icc_right (hst.trans htb)) ordConnected_Icc).congr hFirst).union_Icc
      (hδ.congr hMiddle)
  have hζ : (cones).IsCausalCurveOn ζ (Icc a b) :=
    hζLeft.union_Icc ((hγ.mono (Icc_subset_Icc_left (has.trans hst)) ordConnected_Icc).congr hgz)
  have hζK : MapsTo ζ (Icc a b) K := by
    intro u hu
    rcases le_total u s with hus | hsu
    · rw [← hFirst ⟨hu.1, hus⟩]
      exact hγK hu
    rcases le_total u t with hut | htu
    · rw [← hMiddle ⟨hsu, hut⟩]
      exact hδK ⟨hsu, hut⟩
    · rw [← hgz ⟨htu, hu.2⟩]
      exact hγK hu
  have hζMax := hMax ζ hζ hζK (hFirst ⟨le_rfl, has⟩).symm (hgz ⟨htb, le_rfl⟩).symm
  have hζSplit : lorentzianLength I ζ a b =
      lorentzianLength I γ a s + lorentzianLength I δ s t + lorentzianLength I γ t b := by
    rw [← hζ.isLocallyLipschitzCurveOn.lorentzianLength_add (has.trans hst) htb,
      ← hζLeft.isLocallyLipschitzCurveOn.lorentzianLength_add has hst,
      ← lorentzianLength_congr has hFirst, ← lorentzianLength_congr hst hMiddle,
      ← lorentzianLength_congr htb hgz]
  have hγSplit : lorentzianLength I γ a b =
      lorentzianLength I γ a s + lorentzianLength I γ s t + lorentzianLength I γ t b := by
    have hγLeft := (hγ.mono (Icc_subset_Icc_right htb) ordConnected_Icc).isLocallyLipschitzCurveOn
    rw [← hγ.isLocallyLipschitzCurveOn.lorentzianLength_add (has.trans hst) htb,
      ← hγLeft.lorentzianLength_add has hst]
  rw [hζSplit, hγSplit] at hζMax
  linarith

end Coelestis.GeneralRelativity
