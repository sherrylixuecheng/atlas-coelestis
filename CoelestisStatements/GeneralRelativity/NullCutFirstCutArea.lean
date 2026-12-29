import CoelestisStatements.GeneralRelativity.NullCutPullbackScreenArea

/-!
# GR-27 · Nondegenerate first cut: `det h > 0` propagates along the generators

`null_cut_area_le_of_generator_family` (and its transport form
`null_cut_area_le_of_null_generators_pullback`) assumes `det h > 0` on every cut strictly between
the first and the later cut, where `h = Eᵀ g E` is the pulled-back screen metric. This module
removes that hypothesis. It keeps only `det h > 0` on the first cut `s = 0`: the first cut is a
nondegenerate spacelike cross-section.

Positivity between the cuts follows from Liouville's argument:

* wherever `det h > 0`, Jacobi's formula (`screen_det_hasDerivAt`) and the pointwise identity
  `½ tr(h⁻¹ h′) = ∇ₐkᵃ` (`expansion_eq_pullback_screenExpansion`) give
  `(det h)′ = 2θ det h` with `θ = ∇ₐkᵃ` along the generator;
* `θ` is the expansion of one smooth field `k` on the chart, so it is continuous along the
  generator (`null_generator_expansion_hasDerivAt`) and bounded by some `C` on each compact arc;
* `det h · exp(2C s)` is then nondecreasing on any interval where `det h > 0`, so `det h` cannot
  reach `0` (`pos_of_hasDerivAt_mul_of_pos`, a first-zero argument).

No null energy condition is used for this step and no extra hypothesis is added. A focal point
(caustic) of the congruence would need `det h → 0`, so `∫ θ` would have to diverge to `-∞`.
That cannot happen while the generators are integral curves of a single smooth field `k` on
the chart for all `s ≥ 0`, which the host theorems already assume. Focal points of actual horizon
generators are therefore excluded by that existing hypothesis, not by a new one.

Not covered: the event horizon from asymptotic predictability, future completeness across charts,
and cuts with new or joining generators.

Catalogue: GR-27 (corollary `null_cut_area_le_of_generator_family_first_cut`; the other
declarations are unnumbered helpers).
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- Liouville-type comparison: a function continuous on `[0, T]`, positive at `0`, whose derivative
is `θ D` with `|θ| ≤ C` wherever it is positive, cannot reach zero on `[0, T]`. -/
theorem pos_of_hasDerivAt_mul_of_pos {D θ : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hCont : ContinuousOn D (Icc 0 T))
    (hDeriv : ∀ s ∈ Icc 0 T, 0 < D s → HasDerivAt D (θ s * D s) s)
    (hBound : ∀ s ∈ Icc 0 T, |θ s| ≤ C) (hStart : 0 < D 0) : 0 < D T := by
  sorry

/-- **Nondegeneracy propagates along the generators.** If the screen metric `h = Eᵀ g E` of the
first cut has `det h > 0`, it keeps `det h > 0` on the whole future ray. Wherever `det h > 0`,
Jacobi's formula and the pointwise identity `½ tr(h⁻¹ h′) = ∇ₐkᵃ` give `(det h)′ = 2θ det h`. The
expansion `θ = ∇ₐkᵃ` of the smooth field `k` is continuous, hence bounded, along each compact arc
of the generator, so `det h` cannot reach zero. -/
theorem pullback_screen_det_pos {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {γ : ℝ → Fin n → ℝ} {E : ℝ → Matrix (Fin n) ι ℝ}
    (hγU : ∀ s, 0 ≤ s → γ s ∈ U) (hγ : ∀ s, 0 ≤ s → HasDerivAt γ (v (γ s)) s)
    (hTangent : ∀ s, 0 ≤ s → v (γ s) ≠ 0)
    (hTransport : ∀ s, 0 ≤ s → ∀ a A,
      HasDerivAt (fun r => E r a A) (∑ d, pd d (fun z => v z a) (γ s) * E s d A) s)
    (hScreenNull : ∀ A, v (γ 0) ⬝ᵥ (g (γ 0) *ᵥ fun a => E 0 a A) = 0)
    (hFirstPositive : 0 < ((E 0)ᵀ * g (γ 0) * E 0).det) {T : ℝ} (hT : 0 ≤ T) :
    0 < ((E T)ᵀ * g (γ T) * E T).det := by
  sorry

/-- GR-27 area comparison with the pulled-back screen metric, assuming nondegeneracy only on the
first cut. `pullback_screen_det_pos` supplies `det h > 0` between the cuts. -/
theorem null_cut_area_le_of_null_generators_pullback_first_cut {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (γ : X → ℝ → Fin n → ℝ) (E : X → ℝ → Matrix (Fin n) ι ℝ) (t : X → ℝ)
    (hLater : ∀ x, 0 ≤ t x)
    (hGeneratorU : ∀ x s, 0 ≤ s → γ x s ∈ U)
    (hGenerator : ∀ x s, 0 ≤ s → HasDerivAt (γ x) (v (γ x s)) s)
    (hTangent : ∀ x s, 0 ≤ s → v (γ x s) ≠ 0)
    (hRotationFree : ∀ x s, 0 ≤ s → rotation g v (γ x s) = 0)
    (hNullEnergy : ∀ x s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (γ x s) * v (γ x s) a * v (γ x s) b)
    (hScreenTransport : ∀ x s, 0 ≤ s → ∀ a A,
      HasDerivAt (fun r => E x r a A) (∑ d, pd d (fun z => v z a) (γ x s) * E x s d A) s)
    (hScreenNull : ∀ x A, v (γ x 0) ⬝ᵥ (g (γ x 0) *ᵥ fun a => E x 0 a A) = 0)
    (hFirstPositive : ∀ x, 0 < ((E x 0)ᵀ * g (γ x 0) * E x 0).det)
    (hFirstArea : Integrable (fun x => Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det) μ)
    (hLaterArea :
      Integrable (fun x => Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det) μ) :
    (∫ x, Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det ∂μ) ≤
      ∫ x, Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det ∂μ := by
  sorry

/-- **GR-27 area comparison for a `C²` family of null geodesic generators with a nondegenerate
first cut.** As `null_cut_area_le_of_generator_family`, but `det h > 0` is assumed only on the first
cut `s = 0` (a nondegenerate spacelike cross-section). Positivity between the cuts follows: the
generators are integral curves of one smooth field `k` on the chart, so `det h` obeys
`(det h)′ = 2θ det h` with `θ` bounded on compact arcs and cannot vanish. -/
theorem null_cut_area_le_of_generator_family_first_cut {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0) (hn : 2 < n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    [MeasurableSpace (ι → ℝ)] (μ : Measure (ι → ℝ))
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (hF : ContDiff ℝ 2 F) (t : (ι → ℝ) → ℝ)
    (hLater : ∀ y, 0 ≤ t y)
    (hFU : ∀ y s, 0 ≤ s → F (y, s) ∈ U)
    (hFlow : ∀ y s, 0 ≤ s → HasDerivAt (fun r => F (y, r)) (v (F (y, s))) s)
    (hTangent : ∀ y s, 0 ≤ s → v (F (y, s)) ≠ 0)
    (hRotationFree : ∀ y s, 0 ≤ s → rotation g v (F (y, s)) = 0)
    (hNullEnergy : ∀ y s, 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci g a b (F (y, s)) * v (F (y, s)) a * v (F (y, s)) b)
    (hScreenNull : ∀ y A,
      v (F (y, 0)) ⬝ᵥ (g (F (y, 0)) *ᵥ fderiv ℝ F (y, 0) (Pi.single A 1, 0)) = 0)
    (hFirstPositive : ∀ y,
      0 < ((Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a)ᵀ * g (F (y, 0)) *
        Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a).det)
    (hFirstArea : Integrable (fun y => Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a)ᵀ * g (F (y, 0)) *
        Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a).det) μ)
    (hLaterArea : Integrable (fun y => Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a)ᵀ * g (F (y, t y)) *
        Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a).det) μ) :
    (∫ y, Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a)ᵀ * g (F (y, 0)) *
        Matrix.of fun a A => fderiv ℝ F (y, 0) (Pi.single A 1, 0) a).det ∂μ) ≤
      ∫ y, Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a)ᵀ * g (F (y, t y)) *
        Matrix.of fun a A => fderiv ℝ F (y, t y) (Pi.single A 1, 0) a).det ∂μ := by
  sorry

end Coelestis.GeneralRelativity
