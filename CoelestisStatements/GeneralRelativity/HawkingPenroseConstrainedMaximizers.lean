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
  sorry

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
  sorry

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
  sorry

end Coelestis.GeneralRelativity
