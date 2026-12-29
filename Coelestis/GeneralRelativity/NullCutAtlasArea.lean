import Coelestis.GeneralRelativity.NullCutFirstCutArea

/-!
# GR-27 · Area comparison for generators that run through several coordinate charts

Rounds 2–4 (`null_cut_area_le_of_null_generators_pullback_first_cut`,
`null_cut_area_le_of_generator_family_first_cut`) need every generator to stay in one coordinate
chart for all affine times `s ≥ 0`. This module removes that restriction. It uses an explicit atlas:

* charts `i : K`, each with a Lorentzian coordinate metric `g i` and a smooth null geodesic field
  `v i` on an open set `U i`;
* transition maps `φ i j` with Jacobian matrices `dφ i j`. The metric obeys the tensor law
  `g i = (dφ i j)ᵀ (g j ∘ φ i j) (dφ i j)`, which says the charts describe one metric;
* for each generator `x` and chart `i`, an open set `W x i` of affine times during which the
  generator is in chart `i`, with coordinate curve `γ x i` and screen vectors `E x i`. On overlaps
  the curves are related by `φ i j` and the screen vectors by `dφ i j`. Every time `s ≥ 0` lies in
  some `W x i`.

No relation between the fields `v i` of different charts is assumed. On the generators it is
derived from the chain rule (`generator_field_chart_change`).

The steps are:

* `pullback_screen_chart_change`: the pulled-back screen metric `h = Eᵀ g E` is the same in every
  chart (tensor law). So the area density `√det h` is chart-independent;
* `screen_pairing_chart_change`: so is the pairing `Eᵀ g k`;
* `expansion_chart_invariant`: the expansion `∇ₐkᵃ` along the generator is the same in any two
  charts. Both equal `½ tr(h⁻¹ h′)` (round 3), and `h` and its derivative `h′` agree on the open
  overlap. The Christoffel transformation law is not needed;
* `atlas_screen_null_orthogonal`: the screen stays orthogonal to `k` across chart changes. The
  global pairing has derivative zero in every chart;
* `atlas_screen_det_pos`: `det h > 0` propagates across chart changes. A first-zero argument
  (`pos_of_local_propagation`) needs only a local Liouville bound inside one chart around the
  first zero. That is round 4's `pos_of_hasDerivAt_mul_of_pos` on a short interval;
* `null_cut_area_le_of_atlas_generators`: a chart is selected at each time
  (`exists_chart_selection`). The expansion, its derivative and the screen metric in the selected
  chart form single functions of `s`. They satisfy the scalar Raychaudhuri inequality on the whole
  future ray, so round 1's `null_cut_area_le_of_screen_metric` applies.

Not covered: the event horizon from asymptotic predictability, cuts with new or joining generators,
and a Mathlib-manifold formulation (here the atlas is explicit).

Catalogue: GR-27 (main result `null_cut_area_le_of_atlas_generators`; the other declarations are
unnumbered helpers).
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike Filter
open scoped ContDiff Topology

namespace Coelestis.GeneralRelativity

/-- The pulled-back screen metric is invariant under a change of coordinates with Jacobian `P`:
`E₂ = P E₁` and `G₁ = Pᵀ G₂ P` give `E₂ᵀ G₂ E₂ = E₁ᵀ G₁ E₁`. -/
theorem pullback_screen_chart_invariant {n : ℕ} {ι : Type*}
    {P G₁ G₂ : Matrix (Fin n) (Fin n) ℝ} {E₁ E₂ : Matrix (Fin n) ι ℝ}
    (hG : G₁ = Pᵀ * G₂ * P) (hE : E₂ = P * E₁) :
    E₂ᵀ * G₂ * E₂ = E₁ᵀ * G₁ * E₁ := by
  rw [hG, hE, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The screen–generator pairing `Eᵀ G k` is invariant under a change of coordinates with
Jacobian `P`. -/
theorem screen_pairing_chart_invariant {n : ℕ} {ι : Type*} [Fintype ι]
    {P G₁ G₂ : Matrix (Fin n) (Fin n) ℝ} {E₁ E₂ : Matrix (Fin n) ι ℝ} {k₁ k₂ : Fin n → ℝ}
    (hG : G₁ = Pᵀ * G₂ * P) (hE : E₂ = P * E₁) (hk : k₂ = P *ᵥ k₁) :
    E₂ᵀ *ᵥ (G₂ *ᵥ k₂) = E₁ᵀ *ᵥ (G₁ *ᵥ k₁) := by
  rw [hG, hE, hk, transpose_mul]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- Along a curve described in two charts, the tangent vectors are related by the Jacobian of the
transition map (chain rule and uniqueness of derivatives). -/
theorem generator_field_chart_change {n : ℕ} {φ : (Fin n → ℝ) → Fin n → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {γ₁ γ₂ : ℝ → Fin n → ℝ} {k₁ k₂ : Fin n → ℝ} {s : ℝ}
    (hφ : HasFDerivAt φ (Matrix.mulVecLin P).toContinuousLinearMap (γ₁ s))
    (hγ₁ : HasDerivAt γ₁ k₁ s) (hγ₂ : HasDerivAt γ₂ k₂ s)
    (hChange : γ₂ =ᶠ[𝓝 s] fun r => φ (γ₁ r)) : k₂ = P *ᵥ k₁ := by
  have h := (hφ.comp_hasDerivAt s hγ₁).congr_of_eventuallyEq hChange
  rw [hγ₂.unique h]
  simp [LinearMap.coe_toContinuousLinearMap']

/-- The pulled-back screen metric of a generator is the same in any two charts that contain the
same affine time. -/
theorem pullback_screen_chart_change {n : ℕ} {K : Type*}
    {g : K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : K → Set (Fin n → ℝ)}
    {φ : K → K → (Fin n → ℝ) → Fin n → ℝ}
    {dφ : K → K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hMetricChange : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      g i y = (dφ i j y)ᵀ * g j (φ i j y) * dφ i j y)
    {ι : Type*} {W : K → Set ℝ} {γ : K → ℝ → Fin n → ℝ} {E : K → ℝ → Matrix (Fin n) ι ℝ}
    (hγU : ∀ i s, s ∈ W i → γ i s ∈ U i)
    (hγChange : ∀ i j s, s ∈ W i → s ∈ W j → γ j s = φ i j (γ i s))
    (hEChange : ∀ i j s, s ∈ W i → s ∈ W j → E j s = dφ i j (γ i s) * E i s)
    {i j : K} {r : ℝ} (hi : r ∈ W i) (hj : r ∈ W j) :
    (E j r)ᵀ * g j (γ j r) * E j r = (E i r)ᵀ * g i (γ i r) * E i r := by
  have hφU : φ i j (γ i r) ∈ U j := by
    rw [← hγChange i j r hi hj]
    exact hγU j r hj
  refine pullback_screen_chart_invariant ?_ (hEChange i j r hi hj)
  rw [hγChange i j r hi hj]
  exact hMetricChange i j _ (hγU i r hi) hφU

/-- The screen–generator pairing of a generator is the same in any two charts that contain the
same affine time. -/
theorem screen_pairing_chart_change {n : ℕ} {K : Type*}
    {g : K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : K → Set (Fin n → ℝ)}
    {v : K → (Fin n → ℝ) → Fin n → ℝ} {φ : K → K → (Fin n → ℝ) → Fin n → ℝ}
    {dφ : K → K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hφ : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      HasFDerivAt (φ i j) (Matrix.mulVecLin (dφ i j y)).toContinuousLinearMap y)
    (hMetricChange : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      g i y = (dφ i j y)ᵀ * g j (φ i j y) * dφ i j y)
    {ι : Type*} [Fintype ι] {W : K → Set ℝ} {γ : K → ℝ → Fin n → ℝ}
    {E : K → ℝ → Matrix (Fin n) ι ℝ} (hWOpen : ∀ i, IsOpen (W i))
    (hγU : ∀ i s, s ∈ W i → γ i s ∈ U i)
    (hγ : ∀ i s, s ∈ W i → HasDerivAt (γ i) (v i (γ i s)) s)
    (hγChange : ∀ i j s, s ∈ W i → s ∈ W j → γ j s = φ i j (γ i s))
    (hEChange : ∀ i j s, s ∈ W i → s ∈ W j → E j s = dφ i j (γ i s) * E i s)
    {i j : K} {r : ℝ} (hi : r ∈ W i) (hj : r ∈ W j) :
    (E j r)ᵀ *ᵥ (g j (γ j r) *ᵥ v j (γ j r)) = (E i r)ᵀ *ᵥ (g i (γ i r) *ᵥ v i (γ i r)) := by
  have hφU : φ i j (γ i r) ∈ U j := by
    rw [← hγChange i j r hi hj]
    exact hγU j r hj
  have hk := generator_field_chart_change (hφ i j _ (hγU i r hi) hφU) (hγ i r hi) (hγ j r hj)
    (by
      filter_upwards [(hWOpen i).mem_nhds hi, (hWOpen j).mem_nhds hj] with r' h1 h2
      exact hγChange i j r' h1 h2)
  refine screen_pairing_chart_invariant ?_ (hEChange i j r hi hj) hk
  rw [hγChange i j r hi hj]
  exact hMetricChange i j _ (hγU i r hi) hφU

/-- In one chart, the pairing `Eᵀ g k` of transported screen vectors with a null geodesic field
has derivative zero along an integral curve. -/
theorem screen_null_pairing_hasDerivAt_zero {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hg : IsCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {ι : Type*} [Fintype ι] {γ : ℝ → Fin n → ℝ} {E : ℝ → Matrix (Fin n) ι ℝ} {s : ℝ}
    (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s)
    (hE : ∀ a A, HasDerivAt (fun r => E r a A) (∑ d, pd d (fun z => v z a) (γ s) * E s d A) s)
    (A : ι) :
    HasDerivAt (fun r => ((E r)ᵀ *ᵥ (g (γ r) *ᵥ v (γ r))) A) 0 s := by
  have h := screen_pairing_hasDerivAt hg hγU hγ (u := fun r => (E r)ᵀ A)
    (w := fun r => v (γ r)) (fun a => hE a A) (generator_field_hasDerivAt hg.isOpen hv hγU hγ)
  obtain ⟨hMk, hkM⟩ := covDMat_null hg hv hgeo hnull hγU
  have hkG : v (γ s) ᵥ* g (γ s) = g (γ s) *ᵥ v (γ s) := by
    rw [← mulVec_transpose, hg.symm _ hγU]
  have t1 : (E s)ᵀ A ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ v (γ s)) = 0 := by
    rw [← mulVec_mulVec, hMk, mulVec_zero, dotProduct_zero]
  have t2 : v (γ s) ⬝ᵥ ((g (γ s) * covDMat g v (γ s)) *ᵥ (E s)ᵀ A) = 0 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, hkG, dotProduct_mulVec, hkM, zero_dotProduct]
  rw [t1, t2, add_zero] at h
  exact h

/-- Entrywise derivative of the pulled-back screen metric `Eᵀ g E` along an integral curve. -/
theorem pullback_screen_entry_hasDerivAt {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hg : IsCoordMetric g U)
    {ι : Type*} [Fintype ι] {γ : ℝ → Fin n → ℝ} {E : ℝ → Matrix (Fin n) ι ℝ} {s : ℝ}
    (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s)
    (hE : ∀ a A, HasDerivAt (fun r => E r a A) (∑ d, pd d (fun z => v z a) (γ s) * E s d A) s)
    (i j : ι) :
    HasDerivAt (fun r => ((E r)ᵀ * g (γ r) * E r) i j)
      (((E s)ᵀ * (g (γ s) * covDMat g v (γ s)) * E s +
        ((E s)ᵀ * (g (γ s) * covDMat g v (γ s)) * E s)ᵀ) i j) s := by
  have hEntry (r : ℝ) :
      ((E r)ᵀ * g (γ r) * E r) i j = (E r)ᵀ i ⬝ᵥ (g (γ r) *ᵥ (E r)ᵀ j) := by
    rw [mul_mul_apply]
  simp only [hEntry]
  refine (screen_pairing_hasDerivAt hg hγU hγ (u := fun r => (E r)ᵀ i)
    (w := fun r => (E r)ᵀ j) (fun a => hE a i) (fun a => hE a j)).congr_deriv ?_
  rw [Matrix.add_apply, transpose_apply, mul_mul_apply, mul_mul_apply]

/-- Liouville rate in one chart: `(det h)′ = 2θ det h` with `θ = ∇ₐkᵃ`, at a time where the screen
is orthogonal to `k` and `det h > 0`. -/
theorem pullback_screen_det_hasDerivAt {n : ℕ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → Fin n → ℝ} (hgL : IsLorentzianCoordMetric g U)
    (hv : ∀ a, ContDiffOn ℝ ∞ (fun y => v y a) U)
    (hgeo : ∀ y ∈ U, ∀ d, ∑ c, v y c * covD g v d c y = 0)
    (hnull : ∀ y ∈ U, v y ⬝ᵥ (g y *ᵥ v y) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {γ : ℝ → Fin n → ℝ} {E : ℝ → Matrix (Fin n) ι ℝ} {s : ℝ}
    (hγU : γ s ∈ U) (hγ : HasDerivAt γ (v (γ s)) s)
    (hE : ∀ a A, HasDerivAt (fun r => E r a A) (∑ d, pd d (fun z => v z a) (γ s) * E s d A) s)
    (hTangent : v (γ s) ≠ 0) (hOrth : (E s)ᵀ *ᵥ (g (γ s) *ᵥ v (γ s)) = 0)
    (hPos : 0 < ((E s)ᵀ * g (γ s) * E s).det) :
    HasDerivAt (fun r => ((E r)ᵀ * g (γ r) * E r).det)
      (2 * expansion g v (γ s) * ((E s)ᵀ * g (γ s) * E s).det) s := by
  have hJ := screen_det_hasDerivAt (fun r => (E r)ᵀ * g (γ r) * E r) _ s
    (pullback_screen_entry_hasDerivAt hgL.1 hγU hγ hE) hPos.ne'
  have hExp := expansion_eq_pullback_screenExpansion hgL hv hgeo hnull hDim hγU hTangent (E s)
    hOrth (isUnit_iff_ne_zero.mpr hPos.ne')
  unfold screenExpansion at hExp
  refine hJ.congr_deriv ?_
  rw [hExp]
  ring

/-- **Chart invariance of the expansion along a generator.** At an affine time in two charts, with
the screen orthogonal to `k` and `det h > 0`, the expansion `∇ₐkᵃ` computed in either chart is the
same. Both equal `½ tr(h⁻¹ h′)`, and the screen metric `h` and its derivative agree on the open
overlap. -/
theorem expansion_chart_invariant {n : ℕ} {K : Type*}
    {g : K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : K → Set (Fin n → ℝ)}
    {v : K → (Fin n → ℝ) → Fin n → ℝ} {φ : K → K → (Fin n → ℝ) → Fin n → ℝ}
    {dφ : K → K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hgL : ∀ i, IsLorentzianCoordMetric (g i) (U i))
    (hv : ∀ i a, ContDiffOn ℝ ∞ (fun y => v i y a) (U i))
    (hgeo : ∀ i, ∀ y ∈ U i, ∀ d, ∑ c, v i y c * covD (g i) (v i) d c y = 0)
    (hnull : ∀ i, ∀ y ∈ U i, v i y ⬝ᵥ (g i y *ᵥ v i y) = 0)
    (hMetricChange : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      g i y = (dφ i j y)ᵀ * g j (φ i j y) * dφ i j y)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {W : K → Set ℝ} {γ : K → ℝ → Fin n → ℝ} {E : K → ℝ → Matrix (Fin n) ι ℝ}
    (hWOpen : ∀ i, IsOpen (W i)) (hγU : ∀ i s, s ∈ W i → γ i s ∈ U i)
    (hγ : ∀ i s, s ∈ W i → HasDerivAt (γ i) (v i (γ i s)) s)
    (hE : ∀ i s, s ∈ W i → ∀ a A,
      HasDerivAt (fun r => E i r a A) (∑ d, pd d (fun z => v i z a) (γ i s) * E i s d A) s)
    (hγChange : ∀ i j s, s ∈ W i → s ∈ W j → γ j s = φ i j (γ i s))
    (hEChange : ∀ i j s, s ∈ W i → s ∈ W j → E j s = dφ i j (γ i s) * E i s)
    {i j : K} {r : ℝ} (hi : r ∈ W i) (hj : r ∈ W j)
    (hTangentI : v i (γ i r) ≠ 0) (hTangentJ : v j (γ j r) ≠ 0)
    (hOrthI : (E i r)ᵀ *ᵥ (g i (γ i r) *ᵥ v i (γ i r)) = 0)
    (hOrthJ : (E j r)ᵀ *ᵥ (g j (γ j r) *ᵥ v j (γ j r)) = 0)
    (hPos : 0 < ((E i r)ᵀ * g i (γ i r) * E i r).det) :
    expansion (g i) (v i) (γ i r) = expansion (g j) (v j) (γ j r) := by
  have hH : (E j r)ᵀ * g j (γ j r) * E j r = (E i r)ᵀ * g i (γ i r) * E i r :=
    pullback_screen_chart_change hMetricChange hγU hγChange hEChange hi hj
  have hEv : (fun r' => (E j r')ᵀ * g j (γ j r') * E j r') =ᶠ[𝓝 r]
      fun r' => (E i r')ᵀ * g i (γ i r') * E i r' := by
    filter_upwards [(hWOpen i).mem_nhds hi, (hWOpen j).mem_nhds hj] with r' h1 h2
    exact pullback_screen_chart_change hMetricChange hγU hγChange hEChange h1 h2
  have hR : (E j r)ᵀ * (g j (γ j r) * covDMat (g j) (v j) (γ j r)) * E j r +
        ((E j r)ᵀ * (g j (γ j r) * covDMat (g j) (v j) (γ j r)) * E j r)ᵀ =
      (E i r)ᵀ * (g i (γ i r) * covDMat (g i) (v i) (γ i r)) * E i r +
        ((E i r)ᵀ * (g i (γ i r) * covDMat (g i) (v i) (γ i r)) * E i r)ᵀ := by
    ext a b
    refine (pullback_screen_entry_hasDerivAt (hgL j).1 (hγU j r hj) (hγ j r hj) (hE j r hj)
      a b).unique ?_
    refine (pullback_screen_entry_hasDerivAt (hgL i).1 (hγU i r hi) (hγ i r hi) (hE i r hi)
      a b).congr_of_eventuallyEq ?_
    filter_upwards [hEv] with r' h
    rw [h]
  have hPosJ : 0 < ((E j r)ᵀ * g j (γ j r) * E j r).det := by rwa [hH]
  rw [expansion_eq_pullback_screenExpansion (hgL i) (hv i) (hgeo i) (hnull i) hDim (hγU i r hi)
      hTangentI (E i r) hOrthI (isUnit_iff_ne_zero.mpr hPos.ne'),
    expansion_eq_pullback_screenExpansion (hgL j) (hv j) (hgeo j) (hnull j) hDim (hγU j r hj)
      hTangentJ (E j r) hOrthJ (isUnit_iff_ne_zero.mpr hPosJ.ne'), hR, hH]

/-- A chart can be chosen at each affine time `s ≥ 0`, starting with a given chart at `s = 0`, so
that near every `s ≥ 0` the chosen chart contains the time and is either at a nonnegative time or
equal to the chart chosen at `s`. -/
theorem exists_chart_selection {K : Type*} {W : K → Set ℝ} (hWOpen : ∀ i, IsOpen (W i))
    (hCover : ∀ s, 0 ≤ s → ∃ i, s ∈ W i) {i₀ : K} (hFirstChart : 0 ∈ W i₀) :
    ∃ c : ℝ → K, c 0 = i₀ ∧ (∀ s, 0 ≤ s → s ∈ W (c s)) ∧
      ∀ s, 0 ≤ s → ∀ᶠ r in 𝓝 s, r ∈ W (c r) ∧ (0 ≤ r ∨ c r = c s) := by
  classical
  refine ⟨fun s => if hs : 0 < s then (hCover s hs.le).choose else i₀, by simp, ?_, ?_⟩
  · intro s hs
    by_cases hpos : 0 < s
    · simp only [hpos, ↓reduceDIte]
      exact (hCover s hpos.le).choose_spec
    · have hs0 : s = 0 := le_antisymm (not_lt.mp hpos) hs
      subst hs0
      simpa using hFirstChart
  · intro s hs
    rcases hs.lt_or_eq with hpos | hs0
    · filter_upwards [Ioi_mem_nhds hpos] with r hr
      have hr' : 0 < r := hr
      simp only [hr', ↓reduceDIte]
      exact ⟨(hCover r hr'.le).choose_spec, Or.inl hr'.le⟩
    · subst hs0
      filter_upwards [(hWOpen i₀).mem_nhds hFirstChart] with r hr
      by_cases hpos : 0 < r
      · simp only [hpos, ↓reduceDIte]
        exact ⟨(hCover r hpos.le).choose_spec, Or.inl hpos.le⟩
      · exact ⟨by simpa [hpos] using hr, Or.inr (by simp [hpos])⟩

/-- **Screen orthogonality across chart changes.** If the first cut is orthogonal to the
generator in its chart, the transported screen stays orthogonal at every later time, in every
chart that contains that time. -/
theorem atlas_screen_null_orthogonal {n : ℕ} {K : Type*}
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
    {ι : Type*} [Fintype ι]
    {W : K → Set ℝ} {γ : K → ℝ → Fin n → ℝ} {E : K → ℝ → Matrix (Fin n) ι ℝ} {i₀ : K}
    (hWOpen : ∀ i, IsOpen (W i)) (hCover : ∀ s, 0 ≤ s → ∃ i, s ∈ W i)
    (hFirstChart : 0 ∈ W i₀) (hγU : ∀ i s, s ∈ W i → γ i s ∈ U i)
    (hγ : ∀ i s, s ∈ W i → HasDerivAt (γ i) (v i (γ i s)) s)
    (hE : ∀ i s, s ∈ W i → ∀ a A,
      HasDerivAt (fun r => E i r a A) (∑ d, pd d (fun z => v i z a) (γ i s) * E i s d A) s)
    (hγChange : ∀ i j s, s ∈ W i → s ∈ W j → γ j s = φ i j (γ i s))
    (hEChange : ∀ i j s, s ∈ W i → s ∈ W j → E j s = dφ i j (γ i s) * E i s)
    (hStart : (E i₀ 0)ᵀ *ᵥ (g i₀ (γ i₀ 0) *ᵥ v i₀ (γ i₀ 0)) = 0)
    {i : K} {T : ℝ} (hT : 0 ≤ T) (hTi : T ∈ W i) :
    (E i T)ᵀ *ᵥ (g i (γ i T) *ᵥ v i (γ i T)) = 0 := by
  obtain ⟨c, hc0, hcMem, hcEv⟩ := exists_chart_selection hWOpen hCover hFirstChart
  have hInv (j l : K) (r : ℝ) (hj : r ∈ W j) (hl : r ∈ W l) :=
    screen_pairing_chart_change hφ hMetricChange hWOpen hγU hγ hγChange hEChange hj hl
  have hInvT := hInv (c T) i T (hcMem T hT) hTi
  rw [hInvT]
  funext A
  have hDeriv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt
      (fun r => ((E (c r) r)ᵀ *ᵥ (g (c r) (γ (c r) r) *ᵥ v (c r) (γ (c r) r))) A) 0 s := by
    have hW := hcMem s hs
    refine (screen_null_pairing_hasDerivAt_zero (hgL (c s)).1 (hv (c s)) (hgeo (c s))
      (hnull (c s)) (hγU _ s hW) (hγ _ s hW) (hE _ s hW) A).congr_of_eventuallyEq ?_
    filter_upwards [hcEv s hs, (hWOpen (c s)).mem_nhds hW] with r ⟨hr, _⟩ hrs
    rw [hInv (c s) (c r) r hrs hr]
  have hConst := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (f := fun r => ((E (c r) r)ᵀ *ᵥ (g (c r) (γ (c r) r) *ᵥ v (c r) (γ (c r) r))) A)
    (fun r hr => (hDeriv r hr.1).continuousAt.continuousWithinAt)
    (fun r hr => (hDeriv r hr.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
  simp only [hc0, hStart] at hConst
  exact hConst

/-- First-zero argument: a function continuous on `[0, T]`, positive at `0`, that is positive at
every `σ ∈ (0, T]` as soon as it is positive on some `[a, σ)` with `0 ≤ a < σ`, is positive at
`T`. -/
theorem pos_of_local_propagation {D : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hCont : ContinuousOn D (Icc 0 T)) (hStart : 0 < D 0)
    (hLocal : ∀ σ ∈ Ioc 0 T, ∃ a ∈ Ico 0 σ, (∀ b ∈ Ico a σ, 0 < D b) → 0 < D σ) :
    0 < D T := by
  by_contra hNeg
  rw [not_lt] at hNeg
  set S : Set ℝ := Icc 0 T ∩ D ⁻¹' Iic 0 with hS
  have hClosed : IsClosed S := hCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hNe : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hNeg⟩
  have hBdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hσ : sInf S ∈ S := hClosed.csInf_mem hNe hBdd
  have hσD : D (sInf S) ≤ 0 := hσ.2
  have hσpos : 0 < sInf S := by
    rcases hσ.1.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at hσD
      linarith
  obtain ⟨a, ha, hImp⟩ := hLocal (sInf S) ⟨hσpos, hσ.1.2⟩
  have hPos := hImp fun b hb => by
    by_contra hb'
    rw [not_lt] at hb'
    have : sInf S ≤ b := csInf_le hBdd ⟨⟨ha.1.trans hb.1, hb.2.le.trans hσ.1.2⟩, hb'⟩
    exact absurd hb.2 (not_lt.mpr this)
  linarith

/-- **Nondegeneracy propagates across chart changes.** If the first cut has `det h > 0`, then
`det h > 0` at every later time, in every chart that contains it. Inside one chart around a
first zero, round 4's Liouville bound applies on a short interval. -/
theorem atlas_screen_det_pos {n : ℕ} {K : Type*}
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
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    {W : K → Set ℝ} {γ : K → ℝ → Fin n → ℝ} {E : K → ℝ → Matrix (Fin n) ι ℝ} {i₀ : K}
    (hWOpen : ∀ i, IsOpen (W i)) (hCover : ∀ s, 0 ≤ s → ∃ i, s ∈ W i)
    (hFirstChart : 0 ∈ W i₀) (hγU : ∀ i s, s ∈ W i → γ i s ∈ U i)
    (hγ : ∀ i s, s ∈ W i → HasDerivAt (γ i) (v i (γ i s)) s)
    (hE : ∀ i s, s ∈ W i → ∀ a A,
      HasDerivAt (fun r => E i r a A) (∑ d, pd d (fun z => v i z a) (γ i s) * E i s d A) s)
    (hγChange : ∀ i j s, s ∈ W i → s ∈ W j → γ j s = φ i j (γ i s))
    (hEChange : ∀ i j s, s ∈ W i → s ∈ W j → E j s = dφ i j (γ i s) * E i s)
    (hTangent : ∀ i s, s ∈ W i → 0 ≤ s → v i (γ i s) ≠ 0)
    (hStart : (E i₀ 0)ᵀ *ᵥ (g i₀ (γ i₀ 0) *ᵥ v i₀ (γ i₀ 0)) = 0)
    (hFirstPositive : 0 < ((E i₀ 0)ᵀ * g i₀ (γ i₀ 0) * E i₀ 0).det)
    {i : K} {T : ℝ} (hT : 0 ≤ T) (hTi : T ∈ W i) :
    0 < ((E i T)ᵀ * g i (γ i T) * E i T).det := by
  obtain ⟨c, hc0, hcMem, hcEv⟩ := exists_chart_selection hWOpen hCover hFirstChart
  have hInv (j l : K) (r : ℝ) (hj : r ∈ W j) (hl : r ∈ W l) :=
    pullback_screen_chart_change hMetricChange hγU hγChange hEChange hj hl
  have hOrth (l : K) (r : ℝ) (hl : r ∈ W l) (hr : 0 ≤ r) :=
    atlas_screen_null_orthogonal hgL hv hgeo hnull hφ hMetricChange hWOpen hCover hFirstChart
      hγU hγ hE hγChange hEChange hStart hr hl
  have hDetCont (l : K) (r : ℝ) (hl : r ∈ W l) :
      ContinuousAt (fun r' => ((E l r')ᵀ * g l (γ l r') * E l r').det) r := by
    have hM : ContinuousAt (fun r' => (E l r')ᵀ * g l (γ l r') * E l r') r :=
      continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
        (pullback_screen_entry_hasDerivAt (hgL l).1 (hγU l r hl) (hγ l r hl) (hE l r hl)
          a b).continuousAt
    exact (continuous_id.matrix_det).continuousAt.comp hM
  have hDCont : ContinuousOn (fun r => ((E (c r) r)ᵀ * g (c r) (γ (c r) r) * E (c r) r).det)
      (Icc 0 T) := by
    intro r hr
    refine ((hDetCont (c r) r (hcMem r hr.1)).congr ?_).continuousWithinAt
    filter_upwards [hcEv r hr.1, (hWOpen (c r)).mem_nhds (hcMem r hr.1)] with r' h1 h2
    rw [hInv (c r) (c r') r' h2 h1.1]
  have hD0 : 0 < ((E (c 0) 0)ᵀ * g (c 0) (γ (c 0) 0) * E (c 0) 0).det := by
    rw [hc0]
    exact hFirstPositive
  have hLocal : ∀ σ ∈ Ioc 0 T, ∃ a ∈ Ico 0 σ,
      (∀ b ∈ Ico a σ, 0 < ((E (c b) b)ᵀ * g (c b) (γ (c b) b) * E (c b) b).det) →
        0 < ((E (c σ) σ)ᵀ * g (c σ) (γ (c σ) σ) * E (c σ) σ).det := by
    intro σ hσ
    have hσW : σ ∈ W (c σ) := hcMem σ hσ.1.le
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hWOpen (c σ)) σ hσW
    have haσ : max (σ - δ / 2) 0 < σ := max_lt (by linarith) hσ.1
    have ha0 : 0 ≤ max (σ - δ / 2) 0 := le_max_right _ _
    have hsub : ∀ r, max (σ - δ / 2) 0 ≤ r → r ≤ σ → r ∈ W (c σ) := fun r h1 h2 =>
      hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_left (σ - δ / 2) 0])
    refine ⟨max (σ - δ / 2) 0, ⟨ha0, haσ⟩, fun hBefore => ?_⟩
    set a := max (σ - δ / 2) 0 with ha
    have hmem (r : ℝ) (hr : r ∈ Icc 0 (σ - a)) : a + r ∈ W (c σ) ∧ 0 ≤ a + r :=
      ⟨hsub _ (by linarith [hr.1]) (by linarith [hr.2]), by linarith [hr.1]⟩
    have hDa : 0 < ((E (c σ) (a + 0))ᵀ * g (c σ) (γ (c σ) (a + 0)) * E (c σ) (a + 0)).det := by
      have h := hBefore a ⟨le_rfl, haσ⟩
      rw [add_zero, hInv (c a) (c σ) a (hcMem a ha0) (hsub a le_rfl haσ.le)]
      exact h
    have hθCont : ContinuousOn (fun r => 2 * expansion (g (c σ)) (v (c σ)) (γ (c σ) (a + r)))
        (Icc 0 (σ - a)) := by
      intro r hr
      obtain ⟨hW, _⟩ := hmem r hr
      exact ((HasDerivAt.comp_const_add a r (null_generator_expansion_hasDerivAt
        (hgL (c σ)).1 (hv (c σ)) (hγU _ _ hW) (hγ _ _ hW))).continuousAt.const_mul
        2).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hθCont
    have hfCont : ContinuousOn
        (fun r => ((E (c σ) (a + r))ᵀ * g (c σ) (γ (c σ) (a + r)) * E (c σ) (a + r)).det)
        (Icc 0 (σ - a)) := by
      intro r hr
      exact ((hDetCont (c σ) (a + r) (hmem r hr).1).comp
        (continuous_const.add continuous_id).continuousAt).continuousWithinAt
    have hPos := pos_of_hasDerivAt_mul_of_pos
      (D := fun r => ((E (c σ) (a + r))ᵀ * g (c σ) (γ (c σ) (a + r)) * E (c σ) (a + r)).det)
      (θ := fun r => 2 * expansion (g (c σ)) (v (c σ)) (γ (c σ) (a + r))) (C := C)
      (by linarith) hfCont
      (fun r hr hpos => by
        obtain ⟨hW, h0⟩ := hmem r hr
        exact HasDerivAt.comp_const_add a r (pullback_screen_det_hasDerivAt (hgL (c σ))
          (hv (c σ)) (hgeo (c σ)) (hnull (c σ)) hDim (hγU _ _ hW) (hγ _ _ hW) (hE _ _ hW)
          (hTangent _ _ hW h0) (hOrth _ _ hW h0) hpos))
      (fun r hr => by simpa [Real.norm_eq_abs] using hC r hr) hDa
    have hσa : a + (σ - a) = σ := by ring
    simpa only [hσa] using hPos
  have hDT := pos_of_local_propagation hT hDCont hD0 hLocal
  rw [← hInv i (c T) T hTi (hcMem T hT)]
  exact hDT

/-- **GR-27 area comparison for generators that run through several coordinate charts.**
Spacetime is described by an explicit atlas: charts `i : K` with Lorentzian coordinate metrics
`g i` and smooth null geodesic fields `v i` on open sets `U i`, and transition maps `φ i j` with
Jacobians `dφ i j` under which the metric transforms as a tensor. Each generator `x` lies in chart
`i` during an open set `W x i` of affine times. There its coordinate curve `γ x i` is an integral
curve of `v i`, and its screen vectors `E x i` are transported by the linearized flow. On overlaps
the coordinate descriptions are related by `φ i j` and `dφ i j`. The charts cover the whole future
ray `s ≥ 0`. With a nonvanishing, rotation-free generator field, the null energy condition, a first
cut orthogonal to the generators and nondegenerate (`det h > 0`), the total cut area does not
decrease. Each area is computed in any chart containing the cut, and the chart does not matter. -/
theorem null_cut_area_le_of_atlas_generators {n : ℕ} {K : Type*}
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
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : X → K → Set ℝ) (γ : X → K → ℝ → Fin n → ℝ) (E : X → K → ℝ → Matrix (Fin n) ι ℝ)
    (t : X → ℝ) (i₀ i₁ : X → K) (hLater : ∀ x, 0 ≤ t x)
    (hWOpen : ∀ x i, IsOpen (W x i)) (hCover : ∀ x s, 0 ≤ s → ∃ i, s ∈ W x i)
    (hFirstChart : ∀ x, 0 ∈ W x (i₀ x)) (hLaterChart : ∀ x, t x ∈ W x (i₁ x))
    (hGeneratorU : ∀ x i s, s ∈ W x i → γ x i s ∈ U i)
    (hGenerator : ∀ x i s, s ∈ W x i → HasDerivAt (γ x i) (v i (γ x i s)) s)
    (hScreenTransport : ∀ x i s, s ∈ W x i → ∀ a A,
      HasDerivAt (fun r => E x i r a A) (∑ d, pd d (fun z => v i z a) (γ x i s) * E x i s d A) s)
    (hGeneratorChange : ∀ x i j s, s ∈ W x i → s ∈ W x j → γ x j s = φ i j (γ x i s))
    (hScreenChange : ∀ x i j s, s ∈ W x i → s ∈ W x j → E x j s = dφ i j (γ x i s) * E x i s)
    (hTangent : ∀ x i s, s ∈ W x i → 0 ≤ s → v i (γ x i s) ≠ 0)
    (hRotationFree : ∀ x i s, s ∈ W x i → 0 ≤ s → rotation (g i) (v i) (γ x i s) = 0)
    (hNullEnergy : ∀ x i s, s ∈ W x i → 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci (g i) a b (γ x i s) * v i (γ x i s) a * v i (γ x i s) b)
    (hScreenNull : ∀ x,
      (E x (i₀ x) 0)ᵀ *ᵥ (g (i₀ x) (γ x (i₀ x) 0) *ᵥ v (i₀ x) (γ x (i₀ x) 0)) = 0)
    (hFirstPositive : ∀ x,
      0 < ((E x (i₀ x) 0)ᵀ * g (i₀ x) (γ x (i₀ x) 0) * E x (i₀ x) 0).det)
    (hFirstArea : Integrable
      (fun x => Real.sqrt ((E x (i₀ x) 0)ᵀ * g (i₀ x) (γ x (i₀ x) 0) * E x (i₀ x) 0).det) μ)
    (hLaterArea : Integrable (fun x => Real.sqrt
      ((E x (i₁ x) (t x))ᵀ * g (i₁ x) (γ x (i₁ x) (t x)) * E x (i₁ x) (t x)).det) μ) :
    (∫ x, Real.sqrt ((E x (i₀ x) 0)ᵀ * g (i₀ x) (γ x (i₀ x) 0) * E x (i₀ x) 0).det ∂μ) ≤
      ∫ x, Real.sqrt
        ((E x (i₁ x) (t x))ᵀ * g (i₁ x) (γ x (i₁ x) (t x)) * E x (i₁ x) (t x)).det ∂μ := by
  choose c hc0 hcMem hcEv using fun x =>
    exists_chart_selection (hWOpen x) (hCover x) (hFirstChart x)
  have hInv (x : X) (j l : K) (r : ℝ) (hj : r ∈ W x j) (hl : r ∈ W x l) :=
    pullback_screen_chart_change hMetricChange (hGeneratorU x) (hGeneratorChange x)
      (hScreenChange x) hj hl
  have hOrth (x : X) (l : K) (r : ℝ) (hl : r ∈ W x l) (hr : 0 ≤ r) :=
    atlas_screen_null_orthogonal hgL hv hgeo hnull hφ hMetricChange (hWOpen x) (hCover x)
      (hFirstChart x) (hGeneratorU x) (hGenerator x) (hScreenTransport x) (hGeneratorChange x)
      (hScreenChange x) (hScreenNull x) hr hl
  have hPos (x : X) (l : K) (r : ℝ) (hl : r ∈ W x l) (hr : 0 ≤ r) :=
    atlas_screen_det_pos hgL hv hgeo hnull hφ hMetricChange hDim (hWOpen x) (hCover x)
      (hFirstChart x) (hGeneratorU x) (hGenerator x) (hScreenTransport x) (hGeneratorChange x)
      (hScreenChange x) (hTangent x) (hScreenNull x) (hFirstPositive x) hr hl
  have hm : (0 : ℝ) < n - 2 := by
    have : (2 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hLaterEq (x : X) :
      (E x (c x (t x)) (t x))ᵀ * g (c x (t x)) (γ x (c x (t x)) (t x)) * E x (c x (t x)) (t x) =
        (E x (i₁ x) (t x))ᵀ * g (i₁ x) (γ x (i₁ x) (t x)) * E x (i₁ x) (t x) :=
    hInv x (i₁ x) (c x (t x)) (t x) (hLaterChart x) (hcMem x _ (hLater x))
  have hDeriv (x : X) (s : ℝ) (hs : 0 ≤ s) (a b : ι) := (pullback_screen_entry_hasDerivAt
      (hgL _).1 (hGeneratorU x _ s (hcMem x s hs)) (hGenerator x _ s (hcMem x s hs))
      (hScreenTransport x _ s (hcMem x s hs)) a b).congr_of_eventuallyEq (f₁ := fun r =>
        ((E x (c x r) r)ᵀ * g (c x r) (γ x (c x r) r) * E x (c x r) r) a b) (by
      filter_upwards [hcEv x s hs, (hWOpen x (c x s)).mem_nhds (hcMem x s hs)] with
        r ⟨hr, _⟩ hrs
      rw [hInv x (c x s) (c x r) r hrs hr])
  have key := null_cut_area_le_of_screen_metric μ
    (fun x s => (E x (c x s) s)ᵀ * g (c x s) (γ x (c x s) s) * E x (c x s) s)
    (fun x s => (E x (c x s) s)ᵀ * (g (c x s) (γ x (c x s) s) *
        covDMat (g (c x s)) (v (c x s)) (γ x (c x s) s)) * E x (c x s) s +
      ((E x (c x s) s)ᵀ * (g (c x s) (γ x (c x s) s) *
        covDMat (g (c x s)) (v (c x s)) (γ x (c x s) s)) * E x (c x s) s)ᵀ)
    (fun x s => expansion (g (c x s)) (v (c x s)) (γ x (c x s) s))
    (fun x s => ∑ d, v (c x s) (γ x (c x s) s) d *
      pd d (expansion (g (c x s)) (v (c x s))) (γ x (c x s) s)) t hm hLater
    (fun x s hs => by
      have hW := hcMem x s hs
      refine (null_generator_expansion_hasDerivAt (hgL _).1 (hv _) (hGeneratorU x _ s hW)
        (hGenerator x _ s hW)).congr_of_eventuallyEq ?_
      filter_upwards [hcEv x s hs, (hWOpen x (c x s)).mem_nhds hW] with r ⟨hr, hor⟩ hrs
      rcases hor with h0 | heq
      · exact expansion_chart_invariant hgL hv hgeo hnull hMetricChange hDim (hWOpen x)
          (hGeneratorU x) (hGenerator x) (hScreenTransport x) (hGeneratorChange x)
          (hScreenChange x) hr hrs (hTangent x _ r hr h0) (hTangent x _ r hrs h0)
          (hOrth x _ r hr h0) (hOrth x _ r hrs h0) (hPos x _ r hr h0)
      · simp only [heq])
    (fun x s hs => null_generator_raychaudhuri_le (hgL _) (hv _) (hgeo _) (hnull _) hn
      (hGeneratorU x _ s (hcMem x s hs)) (hTangent x _ s (hcMem x s hs) hs)
      (hRotationFree x _ s (hcMem x s hs) hs) (hNullEnergy x _ s (hcMem x s hs) hs))
    (fun x a b s hs => (hDeriv x s hs.1 a b).continuousAt.continuousWithinAt)
    (fun x s hs a b => hDeriv x s hs.1.le a b)
    (fun x s hs => hPos x _ s (hcMem x s hs.1.le) hs.1.le)
    (fun x s hs => expansion_eq_pullback_screenExpansion (hgL _) (hv _) (hgeo _) (hnull _) hDim
      (hGeneratorU x _ s (hcMem x s hs.1.le)) (hTangent x _ s (hcMem x s hs.1.le) hs.1.le) _
      (hOrth x _ s (hcMem x s hs.1.le) hs.1.le)
      (isUnit_iff_ne_zero.mpr (hPos x _ s (hcMem x s hs.1.le) hs.1.le).ne'))
    (by simpa only [hc0] using hFirstArea) (by simpa only [hLaterEq] using hLaterArea)
  simpa only [hc0, hLaterEq] using key

end Coelestis.GeneralRelativity
