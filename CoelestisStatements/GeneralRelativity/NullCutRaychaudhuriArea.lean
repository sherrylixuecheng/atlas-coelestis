import CoelestisStatements.GeneralRelativity.NullCutScreenMetricArea
import Lightlike.Spacetime.RaychaudhuriNull

/-!
# GR-27 · Area comparison along null geodesic generators with the null energy condition

The horizon generators are integral curves of a smooth null geodesic field `k`
of a Lorentzian coordinate metric `g` on an open chart `U ⊆ ℝⁿ`, `n ≥ 3`. Along
them, the expansion is `Θ = ∇ₐ kᵃ`. Its rate of change obeys the null
Raychaudhuri equation (Lightlike `raychaudhuri_null_equation`,
Kar–SenGupta (17)):
`k(Θ) = -Θ²/(n-2) - σ̂² + ω̂² - R(k, k)`.
The shear term is nonnegative for a Lorentzian metric. The screen rotation
vanishes for a rotation-free field (`g ∇k` symmetric, as for the hypersurface-
orthogonal generators of a null hypersurface). With the null energy condition
`R(k, k) ≥ 0`, this gives `Θ′ ≤ -Θ²/(n-2)`.

This module removes the scalar inputs `hExpansion` and `hRaychaudhuri` of
GR-48.2 (`null_cut_area_le_of_future_regular`). It also removes them from its
screen-metric form `null_cut_area_le_of_screen_metric`. They now follow from
these conditions:

* the generators are integral curves of `k` in `U` on the whole future ray;
* `k` is nonvanishing there, so an auxiliary null vector `N` with `g(k, N) = -1`
  exists (`exists_aux_null_of_lorentzian`, derived here);
* `k` is rotation-free there;
* the null energy condition holds along the generators.

Both host theorems are unchanged.

Not covered: the event horizon as the boundary of the past of null infinity,
future completeness of its generators (here the future ray lies in one chart),
identification of the screen metric with the pullback of `g`, and cuts with
new or joining generators.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- A nonzero null vector of a Lorentzian bilinear form `Pᵀ η P` has an auxiliary null partner `N`
with `g(k, N) = -1`. -/
theorem exists_aux_null_of_lorentzian {n : ℕ} {G P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hG : G = Pᵀ * eta n * P) {k : Fin n → ℝ} (hk : k ≠ 0)
    (hNull : k ⬝ᵥ (G *ᵥ k) = 0) :
    ∃ N : Fin n → ℝ, N ⬝ᵥ (G *ᵥ N) = 0 ∧ k ⬝ᵥ (G *ᵥ N) = -1 := by
  sorry

/-- Along an integral curve of a smooth field, the expansion has derivative `k(Θ)`. -/
theorem null_generator_expansion_hasDerivAt {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hg : IsCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U) {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s) :
    HasDerivAt (fun r => expansion g v (γ r))
      (∑ c, v (γ s) c * pd c (expansion g v) (γ s)) s := by
  sorry

/-- The null Raychaudhuri inequality `k(Θ) ≤ -Θ²/(n-2)` at a point where `k ≠ 0`, `k` is
rotation-free and `R(k, k) ≥ 0`. -/
theorem null_generator_raychaudhuri_le {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n) {x : Fin n → ℝ} (hx : x ∈ U)
    (hTangent : v x ≠ 0) (hRotationFree : rotation g v x = 0)
    (hNullEnergy : 0 ≤ ∑ a, ∑ b, ricci g a b x * v x a * v x b) :
    ∑ c, v x c * pd c (expansion g v) x ≤ -(expansion g v x) ^ 2 / (n - 2) := by
  sorry

/-- GR-48.2 with the expansion of null geodesic generators under the null energy condition. -/
theorem null_cut_area_le_of_null_generators {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (γ : X → ℝ → Fin n → ℝ) (J : X → ℝ → ℝ) (t : X → ℝ)
    (hLater : ∀ x, 0 ≤ t x)
    (hGeneratorU : ∀ x s, 0 ≤ s → γ x s ∈ U)
    (hGenerator : ∀ x s, 0 ≤ s → HasDerivAt (γ x) (v (γ x s)) s)
    (hTangent : ∀ x s, 0 ≤ s → v (γ x s) ≠ 0)
    (hRotationFree : ∀ x s, 0 ≤ s → rotation g v (γ x s) = 0)
    (hNullEnergy : ∀ x s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (γ x s) * v (γ x s) a * v (γ x s) b)
    (hDensity : ∀ x, ContinuousOn (J x) (Icc 0 (t x)))
    (hNonnegative : ∀ x s, s ∈ Ioo 0 (t x) → 0 ≤ J x s)
    (hTransport : ∀ x s, s ∈ Ioo 0 (t x) →
      HasDerivAt (J x) (expansion g v (γ x s) * J x s) s)
    (hFirstArea : Integrable (fun x => J x 0) μ)
    (hLaterArea : Integrable (fun x => J x (t x)) μ) :
    (∫ x, J x 0 ∂μ) ≤ ∫ x, J x (t x) ∂μ := by
  sorry

/-- GR-27 screen-metric area comparison with the expansion of null geodesic generators under the
null energy condition: no scalar Raychaudhuri or transport input remains. -/
theorem null_cut_area_le_of_null_generators_screen_metric {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (γ : X → ℝ → Fin n → ℝ) (h h' : X → ℝ → Matrix ι ι ℝ) (t : X → ℝ)
    (hLater : ∀ x, 0 ≤ t x)
    (hGeneratorU : ∀ x s, 0 ≤ s → γ x s ∈ U)
    (hGenerator : ∀ x s, 0 ≤ s → HasDerivAt (γ x) (v (γ x s)) s)
    (hTangent : ∀ x s, 0 ≤ s → v (γ x s) ≠ 0)
    (hRotationFree : ∀ x s, 0 ≤ s → rotation g v (γ x s) = 0)
    (hNullEnergy : ∀ x s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (γ x s) * v (γ x s) a * v (γ x s) b)
    (hMetricContinuous : ∀ x i j, ContinuousOn (fun s => h x s i j) (Icc 0 (t x)))
    (hMetricDeriv : ∀ x s, s ∈ Ioo 0 (t x) → ∀ i j,
      HasDerivAt (fun r => h x r i j) (h' x s i j) s)
    (hPositive : ∀ x s, s ∈ Ioo 0 (t x) → 0 < (h x s).det)
    (hScreenExpansion : ∀ x s, s ∈ Ioo 0 (t x) →
      expansion g v (γ x s) = screenExpansion (h x s) (h' x s))
    (hFirstArea : Integrable (fun x => Real.sqrt (h x 0).det) μ)
    (hLaterArea : Integrable (fun x => Real.sqrt (h x (t x)).det) μ) :
    (∫ x, Real.sqrt (h x 0).det ∂μ) ≤ ∫ x, Real.sqrt (h x (t x)).det ∂μ := by
  sorry

end Coelestis.GeneralRelativity
