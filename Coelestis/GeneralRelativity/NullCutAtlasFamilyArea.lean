import Coelestis.GeneralRelativity.NullCutAtlasArea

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

-- the mixed second derivatives over the product space need more than the default budget
set_option maxHeartbeats 1000000 in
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
  set p : (ι → ℝ) × ℝ := (y₀, s) with hp
  set eA : (ι → ℝ) × ℝ := (Pi.single A 1, 0) with heA
  set e0 : (ι → ℝ) × ℝ := (0, 1) with he0
  have hAt (q : (ι → ℝ) × ℝ) (hq : q ∈ D) : ContDiffAt ℝ 2 F q := hF.contDiffAt (hD.mem_nhds hq)
  have hD1 (q : (ι → ℝ) × ℝ) (hq : q ∈ D) : DifferentiableAt ℝ F q :=
    (hAt q hq).differentiableAt (by norm_num)
  have hD2 : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (((hF.fderiv_of_isOpen hD (m := 1) (by norm_num)).contDiffAt
      (hD.mem_nhds hs)).differentiableAt (by norm_num))
  have hPath (y : ι → ℝ) (r : ℝ) : HasDerivAt (fun r : ℝ => ((y, r) : (ι → ℝ) × ℝ)) e0 r :=
    (hasDerivAt_const r y).prodMk (hasDerivAt_id r)
  -- the `s`-derivative of `F` is the generator field on `D`
  have hTime (q : (ι → ℝ) × ℝ) (hq : q ∈ D) : fderiv ℝ F q e0 = v (F q) := by
    have h1 : HasDerivAt (fun r => F (q.1, r)) (fderiv ℝ F q e0) q.2 :=
      (hD1 q hq).hasFDerivAt.comp_hasDerivAt q.2 (hPath q.1 q.2)
    exact h1.unique (hFlow q.1 q.2 hq)
  -- `r ↦ ∂_A F(y₀, r)` has derivative `∂ₛ∂_A F`
  have hStep1 : HasDerivAt (fun r => fderiv ℝ F (y₀, r) eA)
      (fderiv ℝ (fderiv ℝ F) p e0 eA) s := by
    have h := (hD2.hasFDerivAt.comp_hasDerivAt s (hPath y₀ s)).clm_apply
      (hasDerivAt_const s eA)
    simpa using h
  have hSymm : IsSymmSndFDerivAt ℝ F p := (hAt p hs).isSymmSndFDerivAt (by simp)
  -- `∂_A ∂ₛ F = ∂_A (k ∘ F) = ∂k · ∂_A F`, using the flow equation near `p`
  have hLine (t : ℝ) : HasDerivAt (fun t : ℝ => p + t • eA) eA t := by
    simpa using ((hasDerivAt_id t).smul_const eA).const_add p
  have hp0 : p + (0 : ℝ) • eA = p := by rw [zero_smul, add_zero]
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • eA ∈ D := by
    have hmem : D ∈ 𝓝 (p + (0 : ℝ) • eA) := by rw [hp0]; exact hD.mem_nhds hs
    exact (hLine 0).continuousAt.preimage_mem_nhds hmem
  have hStep2 : HasDerivAt (fun t : ℝ => fderiv ℝ F (p + t • eA) e0)
      (fderiv ℝ (fderiv ℝ F) p eA e0) 0 := by
    have hD2' : DifferentiableAt ℝ (fderiv ℝ F) ((fun t : ℝ => p + t • eA) 0) := by
      simp only [zero_smul, add_zero]; exact hD2
    have h := (hD2'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hLine 0)).clm_apply
      (hasDerivAt_const (0 : ℝ) e0)
    simpa using h
  have hFp : F p ∈ U := hFU p hs
  have hStep3 : HasDerivAt (fun t : ℝ => v (F (p + t • eA)) a)
      (∑ d, pd d (fun z => v z a) (F p) * fderiv ℝ F p eA d) 0 := by
    have hFline : HasDerivAt (fun t : ℝ => F (p + t • eA)) (fderiv ℝ F p eA) 0 := by
      have hD1' : DifferentiableAt ℝ F ((fun t : ℝ => p + t • eA) 0) := by
        simp only [zero_smul, add_zero]; exact hD1 p hs
      have h := hD1'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hLine 0)
      simp only [zero_smul, add_zero] at h
      exact h
    have hva : HasFDerivAt (fun z => v z a) (fderiv ℝ (fun z => v z a) (F p)) (F p) :=
      (differentiableAt_of_contDiffOn (hv a) hU hFp).hasFDerivAt
    have h := hva.comp_hasDerivAt_of_eq (0 : ℝ) hFline (by simp)
    refine h.congr_deriv ?_
    rw [clm_apply_eq_sum]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have hEq : (fun t : ℝ => fderiv ℝ F (p + t • eA) e0 a) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => v (F (p + t • eA)) a :=
    hNear.mono fun t ht => by simp only [hTime _ ht]
  have hStep2a := (hasDerivAt_pi.mp hStep2) a
  have hMixed : fderiv ℝ (fderiv ℝ F) p eA e0 a =
      ∑ d, pd d (fun z => v z a) (F p) * fderiv ℝ F p eA d :=
    hStep2a.unique (hStep3.congr_of_eventuallyEq hEq)
  have hStep1a := (hasDerivAt_pi.mp hStep1) a
  rw [hSymm e0 eA, hMixed] at hStep1a
  exact hStep1a

/-- Chain rule for screen vectors: if `F₂ = φ ∘ F₁` near `p` and `φ` has Jacobian `P` at `F₁ p`,
the label derivatives satisfy `∂_y F₂ = P · ∂_y F₁`. -/
theorem screen_family_chart_change {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F₁ F₂ : (ι → ℝ) × ℝ → Fin n → ℝ} {φ : (Fin n → ℝ) → Fin n → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {p : (ι → ℝ) × ℝ} (hF₁ : DifferentiableAt ℝ F₁ p)
    (hφ : HasFDerivAt φ (Matrix.mulVecLin P).toContinuousLinearMap (F₁ p))
    (hChange : F₂ =ᶠ[𝓝 p] fun q => φ (F₁ q)) :
    (Matrix.of fun a A => fderiv ℝ F₂ p (Pi.single A 1, 0) a) =
      P * Matrix.of fun a A => fderiv ℝ F₁ p (Pi.single A 1, 0) a := by
  have h := (hφ.comp p hF₁.hasFDerivAt).congr_of_eventuallyEq hChange
  rw [h.fderiv]
  ext a A
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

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
  refine null_cut_area_le_of_atlas_generators hgL hv hgeo hnull hφ hMetricChange hn hDim μ
    (fun y i => {s | (y, s) ∈ D i}) (fun y i s => F i (y, s))
    (fun y i s => Matrix.of fun a A => fderiv ℝ (F i) (y, s) (Pi.single A 1, 0) a)
    t i₀ i₁ hLater
    (fun y i => (hDOpen i).preimage (continuous_const.prodMk continuous_id))
    hCover hFirstChart hLaterChart (fun y i s hs => hFU i _ hs) (fun y i s hs => hFlow i y s hs)
    (fun y i s hs a A => screen_transport_of_local_generator_family (hgL i).1.isOpen (hv i)
      (F i) (hDOpen i) (hF i) (hFU i) (hFlow i) y hs a A)
    (fun y i j s hi hj => hFamilyChange i j _ hi hj) ?_
    hTangent hRotationFree hNullEnergy hScreenNull hFirstPositive hFirstArea hLaterArea
  intro y i j s hi hj
  have hiD : (y, s) ∈ D i := hi
  have hjD : (y, s) ∈ D j := hj
  have hUj : φ i j (F i (y, s)) ∈ U j := by
    rw [← hFamilyChange i j _ hiD hjD]
    exact hFU j _ hjD
  refine screen_family_chart_change
    (((hF i).contDiffAt ((hDOpen i).mem_nhds hiD)).differentiableAt (by norm_num))
    (hφ i j _ (hFU i _ hiD) hUj) ?_
  filter_upwards [(hDOpen i).mem_nhds hiD, (hDOpen j).mem_nhds hjD] with q hqi hqj
  exact hFamilyChange i j q hqi hqj

end Coelestis.GeneralRelativity
