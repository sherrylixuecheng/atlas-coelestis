import CoelestisStatements.GeneralRelativity.HawkingPenroseConstrainedMaximizers
import CoelestisStatements.GeneralRelativity.HawkingPenroseWindowLengthLimits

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
  sorry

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
  sorry

end Coelestis.GeneralRelativity
