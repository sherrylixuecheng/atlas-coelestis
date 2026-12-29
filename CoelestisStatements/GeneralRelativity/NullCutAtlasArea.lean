import CoelestisStatements.GeneralRelativity.NullCutFirstCutArea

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
  sorry

/-- The screen–generator pairing `Eᵀ G k` is invariant under a change of coordinates with
Jacobian `P`. -/
theorem screen_pairing_chart_invariant {n : ℕ} {ι : Type*} [Fintype ι]
    {P G₁ G₂ : Matrix (Fin n) (Fin n) ℝ} {E₁ E₂ : Matrix (Fin n) ι ℝ} {k₁ k₂ : Fin n → ℝ}
    (hG : G₁ = Pᵀ * G₂ * P) (hE : E₂ = P * E₁) (hk : k₂ = P *ᵥ k₁) :
    E₂ᵀ *ᵥ (G₂ *ᵥ k₂) = E₁ᵀ *ᵥ (G₁ *ᵥ k₁) := by
  sorry

/-- Along a curve described in two charts, the tangent vectors are related by the Jacobian of the
transition map (chain rule and uniqueness of derivatives). -/
theorem generator_field_chart_change {n : ℕ} {φ : (Fin n → ℝ) → Fin n → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {γ₁ γ₂ : ℝ → Fin n → ℝ} {k₁ k₂ : Fin n → ℝ} {s : ℝ}
    (hφ : HasFDerivAt φ (Matrix.mulVecLin P).toContinuousLinearMap (γ₁ s))
    (hγ₁ : HasDerivAt γ₁ k₁ s) (hγ₂ : HasDerivAt γ₂ k₂ s)
    (hChange : γ₂ =ᶠ[𝓝 s] fun r => φ (γ₁ r)) : k₂ = P *ᵥ k₁ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- A chart can be chosen at each affine time `s ≥ 0`, starting with a given chart at `s = 0`, so
that near every `s ≥ 0` the chosen chart contains the time and is either at a nonnegative time or
equal to the chart chosen at `s`. -/
theorem exists_chart_selection {K : Type*} {W : K → Set ℝ} (hWOpen : ∀ i, IsOpen (W i))
    (hCover : ∀ s, 0 ≤ s → ∃ i, s ∈ W i) {i₀ : K} (hFirstChart : 0 ∈ W i₀) :
    ∃ c : ℝ → K, c 0 = i₀ ∧ (∀ s, 0 ≤ s → s ∈ W (c s)) ∧
      ∀ s, 0 ≤ s → ∀ᶠ r in 𝓝 s, r ∈ W (c r) ∧ (0 ≤ r ∨ c r = c s) := by
  sorry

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
  sorry

/-- First-zero argument: a function continuous on `[0, T]`, positive at `0`, that is positive at
every `σ ∈ (0, T]` as soon as it is positive on some `[a, σ)` with `0 ≤ a < σ`, is positive at
`T`. -/
theorem pos_of_local_propagation {D : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hCont : ContinuousOn D (Icc 0 T)) (hStart : 0 < D 0)
    (hLocal : ∀ σ ∈ Ioc 0 T, ∃ a ∈ Ico 0 σ, (∀ b ∈ Ico a σ, 0 < D b) → 0 < D σ) :
    0 < D T := by
  sorry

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
  sorry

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
  sorry

end Coelestis.GeneralRelativity
