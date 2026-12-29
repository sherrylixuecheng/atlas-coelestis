import CoelestisShared.HawkingPenrosePathPortion
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.InextendibleLimit

/-!
# GR-14 · A causal path limit with an escaping endpoint

When initial points converge and final points escape every compact set,
the distance between endpoints in the pinned proper bump embedding
tends to infinity. This forces the embedded path variation to tend to
infinity. The vendor long-path limit theorem then yields a future
inextendible causal ray and locally uniform convergence after monotone
changes of parameter. The result applies to each half of a sequence
marked at crossings of a compact causal bottleneck, using the reverse
cone for its past half.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Uses the proper embedding and
bounded variation argument of the pinned two-ended limit proof. Written
by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold ContinuousMap
open scoped Topology Manifold ENNReal NNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M] {C : ConeStructure I M}

/-- A convergent starting point and final endpoints escaping compact sets give a future
    inextendible limit ray after reparametrization and subsequence extraction. -/
theorem hawking_penrose_future_limit_of_escaping_path_endpoints
    (hClosed : C.IsClosedConeBundle)
    {c : ℕ → C(unitInterval, M)} (hc : ∀ n, C.IsCausalPath (c n))
    {p : M} (hp : Tendsto (fun n ↦ c n 0) atTop (𝓝 p))
    (hEscape : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, c n 1 ∉ K) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → C(Ici (0 : ℝ), unitInterval)) (Γ : C(Ici (0 : ℝ), M)),
      StrictMono φ ∧
      (∀ n, Monotone (σ n) ∧ σ n ⟨0, self_mem_Ici⟩ = 0) ∧
      C.IsCausalCurveOn (IciExtend Γ) (Ici 0) ∧
      IsFutureInextendibleOn (IciExtend Γ) (Ici 0) ∧ Γ ⟨0, self_mem_Ici⟩ = p ∧
      Tendsto (fun n ↦ (c (φ n)).comp (σ n)) atTop (𝓝 Γ) := by
  sorry

/-- Marked paths with both endpoints escaping compact sets have synchronized past and future
    limits through a point of the compact marking set. The limits are inextendible and glue
    to an ambient causal curve. Both half-path convergences retain the original paths. -/
theorem hawking_penrose_marked_escaping_path_limits
    (hClosed : C.IsClosedConeBundle)
    {K : Set M} (hK : IsCompact K) {c : ℕ → C(unitInterval, M)}
    (hc : ∀ n, C.IsCausalPath (c n)) (mark : ℕ → unitInterval)
    (hInterior : ∀ n, (0 : ℝ) < mark n ∧ (mark n : ℝ) < 1)
    (hMark : ∀ n, c n (mark n) ∈ K)
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, c n 0 ∉ L ∧ c n 1 ∉ L) :
    ∃ (φ : ℕ → ℕ) (x : M) (σPast σFuture : ℕ → C(Ici (0 : ℝ), unitInterval))
      (ΓPast ΓFuture : C(Ici (0 : ℝ), M)),
      let Γ := (Iic (0 : ℝ)).piecewise (fun t ↦ IciExtend ΓPast (-t)) (IciExtend ΓFuture)
      StrictMono φ ∧ x ∈ K ∧ Γ 0 = x ∧ C.IsCausalCurveOn Γ univ ∧
      IsPastInextendibleOn Γ univ ∧ IsFutureInextendibleOn Γ univ ∧
      ΓPast ⟨0, self_mem_Ici⟩ = x ∧ ΓFuture ⟨0, self_mem_Ici⟩ = x ∧
      (∀ n, Monotone (σPast n) ∧ Monotone (σFuture n) ∧
        σPast n ⟨0, self_mem_Ici⟩ = 0 ∧ σFuture n ⟨0, self_mem_Ici⟩ = 0) ∧
      Tendsto (fun n ↦ (c (φ n)).comp
        ((hawkingPenrosePathPortion (mark (φ n)) 0).comp (σPast n))) atTop (𝓝 ΓPast) ∧
      Tendsto (fun n ↦ (c (φ n)).comp
        ((hawkingPenrosePathPortion (mark (φ n)) 1).comp (σFuture n))) atTop (𝓝 ΓFuture) := by
  sorry

/-- The synchronized half-path clocks join at the marked parameter. The full original
    paths then converge in the compact-open topology on the entire real line. -/
theorem hawking_penrose_joined_escaping_path_limit
    (hClosed : C.IsClosedConeBundle)
    {K : Set M} (hK : IsCompact K) {c : ℕ → C(unitInterval, M)}
    (hc : ∀ n, C.IsCausalPath (c n)) (mark : ℕ → unitInterval)
    (hInterior : ∀ n, (0 : ℝ) < mark n ∧ (mark n : ℝ) < 1)
    (hMark : ∀ n, c n (mark n) ∈ K)
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, c n 0 ∉ L ∧ c n 1 ∉ L) :
    ∃ (φ : ℕ → ℕ) (x : M) (θ : ℕ → C(ℝ, unitInterval)) (Γ : C(ℝ, M)),
      StrictMono φ ∧ x ∈ K ∧ Γ 0 = x ∧ C.IsCausalCurveOn Γ univ ∧
      IsPastInextendibleOn Γ univ ∧ IsFutureInextendibleOn Γ univ ∧
      (∀ n, Monotone (θ n) ∧ θ n 0 = mark (φ n)) ∧
      Tendsto (fun n ↦ (c (φ n)).comp (θ n)) atTop (𝓝 Γ) := by
  sorry

/-- Compact-open convergence on an interior window controls the full interval of the original
    path parameters between its two reparametrized endpoints. When the limit endpoints
    differ, this original interval eventually has strictly positive parameter width. -/
theorem hawking_penrose_eventually_original_window_inside_open
    {c : ℕ → C(unitInterval, M)}
    {σ : ℕ → C(Ici (0 : ℝ), unitInterval)} (hσ : ∀ n, Monotone (σ n))
    {Γ : C(Ici (0 : ℝ), M)}
    (hConv : Tendsto (fun n ↦ (c n).comp (σ n)) atTop (𝓝 Γ))
    {a b : Ici (0 : ℝ)} (hab : a ≤ b) (hDistinct : Γ a ≠ Γ b)
    {U : Set M} (hU : IsOpen U) (hΓ : MapsTo Γ (Icc a b) U) :
    ∀ᶠ n in atTop, σ n a < σ n b ∧ MapsTo (c n) (Icc (σ n a) (σ n b)) U := by
  sorry

end Coelestis.GeneralRelativity
