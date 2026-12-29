import CoelestisStatements.GeneralRelativity.NullCutRaychaudhuriArea

/-!
# GR-27 · Screen metric as the pullback of `g` along the generator flow

The cuts of the horizon are carried along the null generators. A tangent vector to the first cut,
dragged by the generator flow, obeys the linearized flow equation `E′ = ∂k · E`. For a `C²` family
`F(y, s)` of generators these vectors are `∂_y F`
(`screen_transport_of_generator_family`, symmetry of second derivatives). The screen metric of
the cut at affine time `s` is then the pullback `h = Eᵀ g E`.

For a null geodesic field `k` this module proves `½ tr(h⁻¹ h′) = ∇ₐ kᵃ` between the cuts. It is the
coordinate form of `θ = ½ q^{ab} ℒ_k q_ab`. The steps are:

* `lowered_covD_add_transpose`: `g∇k + (g∇k)ᵀ = g∂k + (g∂k)ᵀ + k(g)`, metric compatibility of
  the Christoffel symbols;
* `screen_pairing_hasDerivAt`: `d/ds g(u, w) = g(u, ∇_w k) + g(w, ∇_u k)` for transported `u, w`;
  hence `h′ = Eᵀ L E + (Eᵀ L E)ᵀ` with `L = g∇k`;
* `screen_null_orthogonal`: transported vectors that start orthogonal to `k` stay orthogonal,
  because `k` is null and geodesic;
* `trace_eq_screen_trace`: with `∇k` annihilating `k` on both sides, an auxiliary vector `N` with
  `g(k, N) = -1` and `g(N, E) = 0` completes `(k, N, E)` to a basis, and
  `tr ∇k = tr(h⁻¹ Eᵀ L E)`. Here `card ι + 2 = n`, and `N` is derived from the Lorentzian frame;
* `expansion_eq_pullback_screenExpansion`: the pointwise identity.

`null_cut_area_le_of_null_generators_pullback` removes the inputs `hScreenExpansion`,
`hMetricContinuous` and `hMetricDeriv` of `null_cut_area_le_of_null_generators_screen_metric`.
`null_cut_area_le_of_generator_family` states the result for a `C²` family of generators. Its
remaining hypotheses are these:

* Lorentzian coordinate metric with a smooth null geodesic field on one chart;
* the generators stay in the chart for all `s ≥ 0`;
* `k` is nonvanishing and rotation-free, with `R(k, k) ≥ 0`;
* the first cut is orthogonal to the generators;
* `det h > 0` between the cuts;
* integrability of the areas.

The host theorems are unchanged. Rotation-freeness is used only for the Raychaudhuri step. The
identification of `θ` does not need it.

Not covered: the event horizon from asymptotic predictability, future completeness across charts,
and cuts with new or joining generators.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike
open scoped ContDiff

namespace Coelestis.GeneralRelativity

/-- Trace of a linear map that annihilates a null vector `k` on both sides, computed on a screen
spanned by the columns of `E`. -/
theorem trace_eq_screen_trace {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hDim : Fintype.card ι + 2 = n) {G M : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G)
    {k N : Fin n → ℝ} (E : Matrix (Fin n) ι ℝ)
    (hMk : M *ᵥ k = 0) (hkM : (G *ᵥ k) ᵥ* M = 0)
    (hkk : k ⬝ᵥ (G *ᵥ k) = 0) (hkN : k ⬝ᵥ (G *ᵥ N) = -1)
    (hkE : Eᵀ *ᵥ (G *ᵥ k) = 0) (hNE : Eᵀ *ᵥ (G *ᵥ N) = 0)
    (hh : IsUnit (Eᵀ * G * E).det) :
    M.trace = ((Eᵀ * G * E)⁻¹ * (Eᵀ * (G * M) * E)).trace := by
  sorry

/-- `g ∇k + (g ∇k)ᵀ = g ∂k + (g ∂k)ᵀ + k(g)`: the symmetrized lowered covariant derivative of a field
is the Lie derivative of the coordinate metric along it (metric compatibility of the Christoffel
symbols). -/
theorem lowered_covD_add_transpose {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} (v : (Fin n → ℝ) → Fin n → ℝ) (hg : IsCoordMetric g U)
    {y : Fin n → ℝ} (hy : y ∈ U) :
    g y * covDMat g v y + (g y * covDMat g v y)ᵀ =
      g y * Matrix.of (fun a d => pd d (fun z => v z a) y) +
        (g y * Matrix.of (fun a d => pd d (fun z => v z a) y))ᵀ +
        Matrix.of (fun a b => ∑ c, v y c * pd c (fun z => g z a b) y) := by
  sorry

/-- Pure algebra behind the pairing derivative. -/
theorem pairing_rate_algebra {n : ℕ} {G D G' L : Matrix (Fin n) (Fin n) ℝ} (hG : Gᵀ = G)
    (hL : L + Lᵀ = G * D + (G * D)ᵀ + G') (u w : Fin n → ℝ) :
    (D *ᵥ u) ⬝ᵥ (G *ᵥ w) + u ⬝ᵥ (G' *ᵥ w) + u ⬝ᵥ (G *ᵥ (D *ᵥ w)) =
      u ⬝ᵥ (L *ᵥ w) + w ⬝ᵥ (L *ᵥ u) := by
  sorry

/-- Along an integral curve `γ` of `k`, two vector fields `u`, `w` transported by the linearized
flow (`u′ = ∂k · u`) have `d/ds g(u, w) = g(u, ∇_w k) + g(w, ∇_u k)`. -/
theorem screen_pairing_hasDerivAt {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hg : IsCoordMetric g U)
    {γ : ℝ → Fin n → ℝ} {s : ℝ} (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s)
    {u w : ℝ → Fin n → ℝ}
    (hu : ∀ a, HasDerivAt (fun r => u r a) (∑ d, pd d (fun z => v z a) (γ s) * u s d) s)
    (hw : ∀ a, HasDerivAt (fun r => w r a) (∑ d, pd d (fun z => v z a) (γ s) * w s d) s) :
    HasDerivAt (fun r => u r ⬝ᵥ (g (γ r) *ᵥ w r))
      (u s ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ w s) +
        w s ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ u s)) s := by
  sorry

/-- Along an integral curve of `k`, the field `k` itself is transported by the linearized flow. -/
theorem generator_field_hasDerivAt {n : ℕ} {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ}
    (hU : IsOpen U) (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U) {γ : ℝ → Fin n → ℝ} {s : ℝ}
    (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s) (a : Fin n) :
    HasDerivAt (fun r => v (γ r) a) (∑ d, pd d (fun z => v z a) (γ s) * v (γ s) d) s := by
  sorry

/-- A transported vector that starts orthogonal to a null geodesic generator stays orthogonal. -/
theorem screen_null_orthogonal {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin n → ℝ)} {v : (Fin n → ℝ) → Fin n → ℝ} (hg : IsCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {γ : ℝ → Fin n → ℝ} {u : ℝ → Fin n → ℝ}
    (hγU : ∀ s, 0 ≤ s → γ s ∈ U) (hγ : ∀ s, 0 ≤ s → HasDerivAt γ (v (γ s)) s)
    (hu : ∀ s, 0 ≤ s → ∀ a,
      HasDerivAt (fun r => u r a) (∑ d, pd d (fun z => v z a) (γ s) * u s d) s)
    (hStart : v (γ 0) ⬝ᵥ (g (γ 0) *ᵥ u 0) = 0) {T : ℝ} (hT : 0 ≤ T) :
    v (γ T) ⬝ᵥ (g (γ T) *ᵥ u T) = 0 := by
  sorry

/-- **Screen expansion of the pulled-back metric.** At a point where `k ≠ 0` is a null geodesic
field and the columns of `E` span a screen orthogonal to `k` with nondegenerate induced metric
`h = Eᵀ g E`, the expansion `∇ₐkᵃ` equals `½ tr(h⁻¹ h′)` for the rate
`h′ = Eᵀ (g∇k) E + (Eᵀ (g∇k) E)ᵀ` of `h` under the linearized flow. -/
theorem expansion_eq_pullback_screenExpansion {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {y : Fin n → ℝ} (hy : y ∈ U) (hTangent : v y ≠ 0) (E : Matrix (Fin n) ι ℝ)
    (hScreenNull : Eᵀ *ᵥ (g y *ᵥ v y) = 0) (hNondeg : IsUnit (Eᵀ * g y * E).det) :
    expansion g v y = screenExpansion (Eᵀ * g y * E)
      (Eᵀ * (g y * covDMat g v y) * E + (Eᵀ * (g y * covDMat g v y) * E)ᵀ) := by
  sorry

/-- **GR-27 area comparison with the screen metric pulled back along the generators.** The screen
metric of each cut is the pullback `h = Eᵀ g E` of the spacetime metric, where the columns `E` are
tangent vectors to the cuts dragged along the generator flow (`E′ = ∂k · E`, the linearized flow)
and orthogonal to the generators on the first cut. Compared with
`null_cut_area_le_of_null_generators_screen_metric`, the inputs `hScreenExpansion`,
`hMetricContinuous` and `hMetricDeriv` are removed: they follow from the transport, the initial
orthogonality and the null geodesic field. -/
theorem null_cut_area_le_of_null_generators_pullback {n : ℕ}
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
    (hPositive : ∀ x s, s ∈ Ioo 0 (t x) → 0 < ((E x s)ᵀ * g (γ x s) * E x s).det)
    (hFirstArea : Integrable (fun x => Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det) μ)
    (hLaterArea :
      Integrable (fun x => Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det) μ) :
    (∫ x, Real.sqrt ((E x 0)ᵀ * g (γ x 0) * E x 0).det ∂μ) ≤
      ∫ x, Real.sqrt ((E x (t x))ᵀ * g (γ x (t x)) * E x (t x)).det ∂μ := by
  sorry

/-- Tangent vectors to the cuts of a `C²` family of generators `F(y, s)` (labels `y`, affine
parameter `s`) are transported by the linearized flow: `∂ₛ ∂_A F = ∂k · ∂_A F`. The proof uses the
symmetry of second derivatives. -/
theorem screen_transport_of_generator_family {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hU : IsOpen U) (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) × ℝ → Fin n → ℝ) (hF : ContDiff ℝ 2 F)
    (hFU : ∀ y s, 0 ≤ s → F (y, s) ∈ U)
    (hFlow : ∀ y s, 0 ≤ s → HasDerivAt (fun r => F (y, r)) (v (F (y, s))) s)
    (y₀ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (a : Fin n) (A : ι) :
    HasDerivAt (fun r => fderiv ℝ F (y₀, r) (Pi.single A 1, 0) a)
      (∑ d, pd d (fun z => v z a) (F (y₀, s)) * fderiv ℝ F (y₀, s) (Pi.single A 1, 0) d) s := by
  sorry

/-- **GR-27 area comparison for a `C²` family of null geodesic generators.** The generators are
`s ↦ F(y, s)`, labelled by `y ∈ ℝ^ι` with measure `μ`, integral curves of a smooth null geodesic
field `k` of a Lorentzian coordinate metric on one chart. The cut at time `t(y)` carries the pullback
metric `h = (∂_y F)ᵀ g (∂_y F)`. The first cut is orthogonal to the generators. With the null energy
condition and a rotation-free, nonvanishing `k`, the total cut area does not decrease. -/
theorem null_cut_area_le_of_generator_family {n : ℕ}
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
    (hPositive : ∀ y s, s ∈ Ioo 0 (t y) →
      0 < ((Matrix.of fun a A => fderiv ℝ F (y, s) (Pi.single A 1, 0) a)ᵀ * g (F (y, s)) *
        Matrix.of fun a A => fderiv ℝ F (y, s) (Pi.single A 1, 0) a).det)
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
