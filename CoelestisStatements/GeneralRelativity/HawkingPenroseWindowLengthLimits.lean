import CoelestisStatements.GeneralRelativity.HawkingPenroseConstrainedMaximizers
import CoelestisStatements.GeneralRelativity.HawkingPenroseEscapingPathLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.LengthLimit

/-!
# GR-14 · Upper semicontinuity of lengths on moving path windows

On a fixed compact window of a limit ray with distinct endpoint events,
the original approximating parameter endpoints eventually have positive
width. Normalize the limit window and each moving original window to
the unit interval by increasing affine maps. The change of parameter
between them is continuous, monotone and fixes both endpoints. The
pinned length limit theorem therefore gives the upper bound for the
actual lengths before the possibly singular reparametrizations.

This is the upper comparison needed for the interior-window step of
Minguzzi, arXiv:1709.06494, Theorem 2.70. For the lower comparison, strong causality localizes causal plainness
to the prescribed open set. Timelike collars inside it let a competitor
of strictly greater proper time persist under endpoint perturbations.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap MeasureTheory PseudoRiemannian PseudoInnerProductSpace
open scoped Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "cones" => TimeOrientation.coneStructure o

/-- An upper bound on the limit-window length gives an eventual strict upper bound on
    the actual proper times of the moving original windows. -/
theorem hawking_penrose_eventually_moving_window_length_lt
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (cones).IsCausalPath (c n))
    {σ : ℕ → C(Ici (0 : ℝ), unitInterval)} (hσ : ∀ n, Monotone (σ n))
    {Γ : C(Ici (0 : ℝ), M)} (hΓ : (cones).IsCausalCurveOn (IciExtend Γ) (Ici 0))
    (hConv : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 Γ))
    {a b : Ici (0 : ℝ)} (hab : a ≤ b) (hDistinct : Γ a ≠ Γ b)
    {r : ℝ} (hr : lorentzianLength I (IciExtend Γ) a b < r) :
    ∀ᶠ n in atTop, lorentzianLength I (Set.IccExtend zero_le_one (c n)) (σ n a) (σ n b) < r := by
  sorry

/-- A positive length threshold strictly below an interior competitor's length persists
    under small endpoint perturbations, with competitors staying in the same open set. -/
theorem hawking_penrose_interior_competitor_length_lower
    [TopologicalSpace.MetrizableSpace M] (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {U : TopologicalSpace.Opens M} {c : C(unitInterval, M)} (hc : (cones).IsCausalPath c)
    (hImage : ∀ t, c t ∈ U) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < lorentzianLength I (Set.IccExtend zero_le_one c) 0 1) :
    ∃ P ∈ 𝓝 (c 0), ∃ Q ∈ 𝓝 (c 1), ∀ p ∈ P, ∀ q ∈ Q,
      ∃ δ : C(unitInterval, M), (cones).IsCausalPath δ ∧ δ 0 = p ∧ δ 1 = q ∧
        (∀ t, δ t ∈ U) ∧ r < lorentzianLength I (Set.IccExtend zero_le_one δ) 0 1 := by
  sorry

/-- Any fixed half-window with distinct endpoints of a limit of constrained maximizing paths
    is ambient maximizing when the constraints eventually contain every fixed compact set. -/
theorem hawking_penrose_half_window_maximizes_in_ambient_limit
    [SigmaCompactSpace M] [TopologicalSpace.MetrizableSpace M] (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {D : ℕ → Set M} (hExhaust : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, L ⊆ D n)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (cones).IsCausalPath (c n))
    (hImage : ∀ n t, c n t ∈ D n)
    (hMax : ∀ n, ENNReal.ofReal (lorentzianLength I (Set.IccExtend zero_le_one (c n)) 0 1) =
      hawkingPenroseConstrainedTimeSeparation o (D n) (c n 0) (c n 1))
    {σ : ℕ → C(Ici (0 : ℝ), unitInterval)} (hσ : ∀ n, Monotone (σ n))
    {Γ : C(Ici (0 : ℝ), M)} (hΓ : (cones).IsCausalCurveOn (IciExtend Γ) (Ici 0))
    (hConv : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 Γ))
    {a b : Ici (0 : ℝ)} (hab : a ≤ b) (hDistinct : Γ a ≠ Γ b)
    {γ : ℝ → M} (hγ : (cones).IsCausalCurveOn γ (Icc (a : ℝ) (b : ℝ)))
    (hFrom : γ a = Γ a) (hTo : γ b = Γ b) :
    lorentzianLength I γ a b ≤ lorentzianLength I (IciExtend Γ) a b := by
  sorry

/-- The limit of the original constrained maximizing paths maximizes on every finite
    ambient window. A translation sends each left endpoint to the origin of a half-line,
    allowing a single comparison for windows on either side of, or across, the mark. -/
theorem hawking_penrose_all_windows_maximize_in_ambient_limit
    [SigmaCompactSpace M] [TopologicalSpace.MetrizableSpace M] (hPlain : (cones).IsCausallyPlain)
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    {D : ℕ → Set M} (hExhaust : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, L ⊆ D n)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, (cones).IsCausalPath (c n))
    (hImage : ∀ n t, c n t ∈ D n)
    (hMax : ∀ n, ENNReal.ofReal (lorentzianLength I (Set.IccExtend zero_le_one (c n)) 0 1) =
      hawkingPenroseConstrainedTimeSeparation o (D n) (c n 0) (c n 1))
    {θ : ℕ → C(ℝ, unitInterval)} (hθ : ∀ n, Monotone (θ n))
    {Γ : C(ℝ, M)} (hΓ : (cones).IsCausalCurveOn Γ univ)
    (hConv : Tendsto (fun n ↦ (c n).comp (θ n)) atTop (𝓝 Γ)) :
    ∀ a b : ℝ, a ≤ b →
      ENNReal.ofReal (lorentzianLength I Γ a b) = o.timeSeparation (Γ a) (Γ b) := by
  sorry

end Coelestis.GeneralRelativity
