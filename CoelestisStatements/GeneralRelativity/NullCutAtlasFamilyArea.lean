import CoelestisStatements.GeneralRelativity.NullCutAtlasArea

/-!
# GR-27 · Area comparison for `C²` generator families across coordinate charts

Round 5's `null_cut_area_le_of_atlas_generators` takes the screen vectors `E x i` of each chart as
data. It assumes that they are transported by the linearized flow (`hScreenTransport`) and that they
change by the Jacobian on chart overlaps (`hScreenChange`). This module derives both from a family
of generators, chart by chart, as round 3 did for one chart:

* in chart `i` the generators are `s ↦ F i (y, s)`, with labels `y ∈ ℝ^ι`. The map `F i` is `C²` on
  an open set `D i` of (label, affine time) pairs, and only there: no regularity across charts is
  assumed. The sets `D i` cover `s ≥ 0` for every label;
* on `D i` the curves are integral curves of the chart's null geodesic field `v i`;
* on overlaps `F j = φ i j ∘ F i`;
* the screen vectors are the label derivatives `E = ∂_y F i`.

The steps are:

* `screen_transport_of_local_generator_family`: `∂ₛ ∂_A F = ∂k · ∂_A F` at every point of `D i`.
  This is round 3's `screen_transport_of_generator_family` with the global `C²` hypothesis on the
  whole ray replaced by `C²` on an open set. The symmetry of second derivatives is used at the
  point, and the flow equation on a neighbourhood of it;
* `screen_family_chart_change`: `∂_y (φ ∘ F) = dφ · ∂_y F` (chain rule, with `F j = φ ∘ F i` near
  the point);
* `null_cut_area_le_of_atlas_generator_family`: round 5's theorem with `hScreenTransport` and
  `hScreenChange` removed.

Not covered: the event horizon from asymptotic predictability, cuts with new or joining generators,
and a Mathlib-manifold formulation (the atlas is explicit).

Catalogue: GR-27 (proposed main result `null_cut_area_le_of_atlas_generator_family`; the other
declarations are unnumbered helpers).
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike Filter
open scoped ContDiff Topology

namespace Coelestis.GeneralRelativity

/-- Tangent vectors to the cuts of a family of generators `F(y, s)` that is `C²` on an open set `D`
of (label, affine time) pairs are transported by the linearized flow at every point of `D`:
`∂ₛ ∂_A F = ∂k · ∂_A F`. Local version of `screen_transport_of_generator_family`. -/
theorem screen_transport_of_local_generator_family {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hU : IsOpen U) (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) {D : Set ((ι → ℝ) × ℝ)} (hD : IsOpen D)
    (hF : ContDiffOn ℝ 2 F D) (hFU : ∀ p ∈ D, F p ∈ U)
    (hFlow : ∀ y s, (y, s) ∈ D → HasDerivAt (fun r => F (y, r)) (v (F (y, s))) s)
    (y₀ : ι → ℝ) {s : ℝ} (hs : (y₀, s) ∈ D) (a : Fin n) (A : ι) :
    HasDerivAt (fun r => fderiv ℝ F (y₀, r) (Pi.single A 1, 0) a)
      (∑ d, pd d (fun z => v z a) (F (y₀, s)) * fderiv ℝ F (y₀, s) (Pi.single A 1, 0) d) s := by
  sorry

/-- Chain rule for screen vectors: if `F₂ = φ ∘ F₁` near `p` and `φ` has Jacobian `P` at `F₁ p`,
the label derivatives satisfy `∂_y F₂ = P · ∂_y F₁`. -/
theorem screen_family_chart_change {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F₁ F₂ : (ι → ℝ) × ℝ → Fin n → ℝ} {φ : (Fin n → ℝ) → Fin n → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {p : (ι → ℝ) × ℝ} (hF₁ : DifferentiableAt ℝ F₁ p)
    (hφ : HasFDerivAt φ (Matrix.mulVecLin P).toContinuousLinearMap (F₁ p))
    (hChange : F₂ =ᶠ[𝓝 p] fun q => φ (F₁ q)) :
    (Matrix.of fun a A => fderiv ℝ F₂ p (Pi.single A 1, 0) a) =
      P * Matrix.of fun a A => fderiv ℝ F₁ p (Pi.single A 1, 0) a := by
  sorry

/-- **GR-27 area comparison for `C²` generator families across coordinate charts.** Spacetime is
described by an explicit atlas, as in `null_cut_area_le_of_atlas_generators`: charts `i : K` with
Lorentzian coordinate metrics `g i` and smooth null geodesic fields `v i` on open sets `U i`, and
transition maps `φ i j` with Jacobians `dφ i j` under which the metric transforms as a tensor. In
chart `i` the generators form a family `s ↦ F i (y, s)`, labelled by `y ∈ ℝ^ι` with measure `μ`.
The map `F i` is `C²` on an open set `D i` of (label, affine time) pairs and its curves are integral
curves of `v i` there. On overlaps `F j = φ i j ∘ F i`, and the sets `D i` cover the future ray
`s ≥ 0` of every label. The cut at time `s` carries the pullback metric
`h = (∂_y F i)ᵀ g i (∂_y F i)`. With a nonvanishing, rotation-free generator field, the null energy
condition, and a first cut orthogonal to the generators and nondegenerate (`det h > 0`), the total
cut area does not decrease. -/
theorem null_cut_area_le_of_atlas_generator_family {n : ℕ} {K : Type*}
    {g : K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : K → Set (Fin n → ℝ)}
    {v : K → (Fin n → ℝ) → Fin n → ℝ} {φ : K → K → (Fin n → ℝ) → Fin n → ℝ}
    {dφ : K → K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hgL : ∀ i, IsLorentzianCoordMetric (g i) (U i))
    (hv : ∀ i a, ContDiffOn ℝ ∞ (fun y => v i y a) (U i))
    (hgeo : ∀ i, ∀ y ∈ U i, ∀ d, ∑ c, v i y c * covD (g i) (v i) d c y = 0)
    (hnull : ∀ i, ∀ y ∈ U i, v i y ⬝ᵥ (g i y *ᵥ v i y) = 0)
    (hφ : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      HasFDerivAt (φ i j) (Matrix.mulVecLin (dφ i j y)).toContinuousLinearMap y)
    (hMetricChange : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      g i y = (dφ i j y)ᵀ * g j (φ i j y) * dφ i j y)
    (hn : 2 < n) {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    [MeasurableSpace (ι → ℝ)] (μ : Measure (ι → ℝ))
    (D : K → Set ((ι → ℝ) × ℝ)) (F : K → (ι → ℝ) × ℝ → Fin n → ℝ)
    (t : (ι → ℝ) → ℝ) (i₀ i₁ : (ι → ℝ) → K) (hLater : ∀ y, 0 ≤ t y)
    (hDOpen : ∀ i, IsOpen (D i)) (hF : ∀ i, ContDiffOn ℝ 2 (F i) (D i))
    (hCover : ∀ y s, 0 ≤ s → ∃ i, (y, s) ∈ D i)
    (hFirstChart : ∀ y, (y, 0) ∈ D (i₀ y)) (hLaterChart : ∀ y, (y, t y) ∈ D (i₁ y))
    (hFU : ∀ i, ∀ p ∈ D i, F i p ∈ U i)
    (hFlow : ∀ i y s, (y, s) ∈ D i → HasDerivAt (fun r => F i (y, r)) (v i (F i (y, s))) s)
    (hFamilyChange : ∀ i j p, p ∈ D i → p ∈ D j → F j p = φ i j (F i p))
    (hTangent : ∀ y i s, (y, s) ∈ D i → 0 ≤ s → v i (F i (y, s)) ≠ 0)
    (hRotationFree : ∀ y i s, (y, s) ∈ D i → 0 ≤ s → rotation (g i) (v i) (F i (y, s)) = 0)
    (hNullEnergy : ∀ y i s, (y, s) ∈ D i → 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci (g i) a b (F i (y, s)) * v i (F i (y, s)) a * v i (F i (y, s)) b)
    (hScreenNull : ∀ y,
      (Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a)ᵀ *ᵥ
        (g (i₀ y) (F (i₀ y) (y, 0)) *ᵥ v (i₀ y) (F (i₀ y) (y, 0))) = 0)
    (hFirstPositive : ∀ y,
      0 < ((Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a)ᵀ *
        g (i₀ y) (F (i₀ y) (y, 0)) *
        Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a).det)
    (hFirstArea : Integrable (fun y => Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a)ᵀ *
        g (i₀ y) (F (i₀ y) (y, 0)) *
        Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a).det) μ)
    (hLaterArea : Integrable (fun y => Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ (F (i₁ y)) (y, t y) (Pi.single A 1, 0) a)ᵀ *
        g (i₁ y) (F (i₁ y) (y, t y)) *
        Matrix.of fun a A => fderiv ℝ (F (i₁ y)) (y, t y) (Pi.single A 1, 0) a).det) μ) :
    (∫ y, Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a)ᵀ *
        g (i₀ y) (F (i₀ y) (y, 0)) *
        Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a).det ∂μ) ≤
      ∫ y, Real.sqrt
      ((Matrix.of fun a A => fderiv ℝ (F (i₁ y)) (y, t y) (Pi.single A 1, 0) a)ᵀ *
        g (i₁ y) (F (i₁ y) (y, t y)) *
        Matrix.of fun a A => fderiv ℝ (F (i₁ y)) (y, t y) (Pi.single A 1, 0) a).det ∂μ := by
  sorry

end Coelestis.GeneralRelativity
