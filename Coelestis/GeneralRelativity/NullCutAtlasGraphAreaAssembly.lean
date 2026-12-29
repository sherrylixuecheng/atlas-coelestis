import Coelestis.GeneralRelativity.NullCutAtlasFamilyArea
import Coelestis.GeneralRelativity.NullCutVariableGraphAreaAssembly

/-!
# GR-27 · Actual graph-cut area across a compatible ambient atlas

The ambient coordinate transition preserves the metric induced by the actual
derivative of a cut map. In a supplied smooth atlas of null generator families,
each endpoint admits a local graph map in the chart chosen at the base label.
Screen orthogonality carries across the overlaps and cancels the generator
component of the derivative of a variable cut time. The integrated graph
areas can then be compared by the existing atlas generator-family result.

The atlas chart domains cover each future ray, the on-overlap family and
metric transition laws are supplied, the later parameter is differentiable,
and both endpoint densities are integrable against a common label measure.
Causal event-horizon construction, new generators, and global identification
of the parametrized integrals with cut image area are separate geometric steps.
Hawking, *Black Holes in General Relativity*, Commun. Math. Phys. 25 (1972),
152–166, §2, doi:10.1007/BF01877517, provides the horizon-area context.

Catalogue id: GR-27.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike Filter
open scoped ContDiff Topology

namespace Coelestis.GeneralRelativity

/-- Changing the ambient coordinates by a differentiable transition with
the metric tensor pullback law preserves the actual cut Gram metric. -/
theorem null_cut_graph_metric_ambient_chart_invariant {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {cut₁ cut₂ : (ι → ℝ) → Fin n → ℝ} {ξ : (Fin n → ℝ) → Fin n → ℝ}
    {g₁ g₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {y : ι → ℝ}
    (hCut : DifferentiableAt ℝ cut₁ y)
    (hξ : HasFDerivAt ξ (Matrix.mulVecLin P).toContinuousLinearMap (cut₁ y))
    (hChange : cut₂ =ᶠ[𝓝 y] fun z => ξ (cut₁ z))
    (hMetric : g₁ (cut₁ y) = Pᵀ * g₂ (ξ (cut₁ y)) * P) :
    nullCutGraphMetric g₂ cut₂ y = nullCutGraphMetric g₁ cut₁ y := by
  let J₁ : Matrix (Fin n) ι ℝ := Matrix.of fun a A => fderiv ℝ cut₁ y (Pi.single A 1) a
  let J₂ : Matrix (Fin n) ι ℝ := Matrix.of fun a A => fderiv ℝ cut₂ y (Pi.single A 1) a
  have hDeriv := (hξ.comp y hCut.hasFDerivAt).congr_of_eventuallyEq hChange
  have hJ : J₂ = P * J₁ := by
    dsimp only [J₁, J₂]
    rw [hDeriv.fderiv]
    ext a A
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  change J₂ᵀ * g₂ (cut₂ y) * J₂ = J₁ᵀ * g₁ (cut₁ y) * J₁
  rw [hChange.eq_of_nhds]
  exact pullback_screen_chart_invariant hMetric hJ

/-- The areas of the actual endpoint graph cuts are ordered under the regular
atlas generator hypotheses, with the ambient chart chosen at each base label. -/
theorem null_cut_graph_area_le_of_atlas_generator_family {n : ℕ} {K : Type*}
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
    (t : (ι → ℝ) → ℝ) (ht : Differentiable ℝ t) (i₀ i₁ : (ι → ℝ) → K) (hLater : ∀ y, 0 ≤ t y)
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
      (nullCutGraphMetric (g (i₀ y)) (fun z => F (i₀ y) (z, 0)) y).det) μ)
    (hLaterArea : Integrable (fun y => Real.sqrt
      (nullCutGraphMetric (g (i₁ y)) (fun z => F (i₁ y) (z, t z)) y).det) μ) :
    (∫ y, Real.sqrt (nullCutGraphMetric (g (i₀ y)) (fun z => F (i₀ y) (z, 0)) y).det ∂μ) ≤
      ∫ y, Real.sqrt (nullCutGraphMetric (g (i₁ y)) (fun z => F (i₁ y) (z, t z)) y).det ∂μ := by
  have hDifferentiable (i : K) (p : (ι → ℝ) × ℝ) (hp : p ∈ D i) :
      DifferentiableAt ℝ (F i) p :=
    ((hF i).contDiffAt ((hDOpen i).mem_nhds hp)).differentiableAt (by norm_num)
  have hScreenChange (y : ι → ℝ) (i j : K) (s : ℝ)
      (hi : (y, s) ∈ D i) (hj : (y, s) ∈ D j) :
      generatorScreenJacobian (F j) (y, s) =
        dφ i j (F i (y, s)) * generatorScreenJacobian (F i) (y, s) := by
    have hUj : φ i j (F i (y, s)) ∈ U j := by
      rw [← hFamilyChange i j _ hi hj]
      exact hFU j _ hj
    refine screen_family_chart_change (hDifferentiable i _ hi)
      (hφ i j _ (hFU i _ hi) hUj) ?_
    filter_upwards [(hDOpen i).mem_nhds hi, (hDOpen j).mem_nhds hj] with q hqi hqj
    exact hFamilyChange i j q hqi hqj
  have hOrth (y : ι → ℝ) (i : K) (s : ℝ) (hs : 0 ≤ s) (hi : (y, s) ∈ D i) (A : ι) :
      v i (F i (y, s)) ⬝ᵥ (g i (F i (y, s)) *ᵥ (generatorScreenJacobian (F i) (y, s))ᵀ A) = 0 := by
    have hPair : (generatorScreenJacobian (F i) (y, s))ᵀ *ᵥ
        (g i (F i (y, s)) *ᵥ v i (F i (y, s))) = 0 :=
      atlas_screen_null_orthogonal hgL hv hgeo hnull hφ hMetricChange
        (W := fun j => {r | (y, r) ∈ D j}) (γ := fun j r => F j (y, r))
        (E := fun j r => generatorScreenJacobian (F j) (y, r))
        (fun j => (hDOpen j).preimage (continuous_const.prodMk continuous_id))
        (hCover y) (hFirstChart y) (fun j r hr => hFU j _ hr) (fun j r hr => hFlow j y r hr)
        (fun j r hr a B => screen_transport_of_local_generator_family (hgL j).1.isOpen
          (hv j) (F j) (hDOpen j) (hF j) (hFU j) (hFlow j) y hr a B)
        (fun j l r hj hl => hFamilyChange j l _ hj hl) (hScreenChange y)
        (hScreenNull y) hs hi
    have hColumn := congrFun hPair A
    change ((generatorScreenJacobian (F i) (y, s))ᵀ A) ⬝ᵥ
      (g i (F i (y, s)) *ᵥ v i (F i (y, s))) = 0 at hColumn
    rw [dotProduct_mulVec, ← mulVec_transpose, (hgL i).1.symm _ (hFU i _ hi),
      dotProduct_comm] at hColumn
    exact hColumn
  have hGraph (τ : (ι → ℝ) → ℝ) (y : ι → ℝ) (i : K)
      (hτ : DifferentiableAt ℝ τ y) (hs : 0 ≤ τ y) (hi : (y, τ y) ∈ D i) :
      nullCutGraphMetric (g i) (fun z => F i (z, τ z)) y =
        (generatorScreenJacobian (F i) (y, τ y))ᵀ * g i (F i (y, τ y)) *
          generatorScreenJacobian (F i) (y, τ y) :=
    null_cut_graph_metric_eq_screen (F i) τ y (g i) (v i (F i (y, τ y)))
      (hDifferentiable i _ hi) hτ (hFlow i y _ hi)
      ((hgL i).1.symm _ (hFU i _ hi)) (hnull i _ (hFU i _ hi)) (hOrth y i _ hs hi)
  have hFirstEq :
      (fun y => Real.sqrt (nullCutGraphMetric (g (i₀ y)) (fun z => F (i₀ y) (z, 0)) y).det) =
        fun y => Real.sqrt ((generatorScreenJacobian (F (i₀ y)) (y, 0))ᵀ *
          g (i₀ y) (F (i₀ y) (y, 0)) * generatorScreenJacobian (F (i₀ y)) (y, 0)).det :=
    funext fun y => congrArg (fun M : Matrix ι ι ℝ => Real.sqrt M.det)
      (hGraph (fun _ => 0) y (i₀ y) (differentiableAt_const _) le_rfl (hFirstChart y))
  have hLaterEq :
      (fun y => Real.sqrt (nullCutGraphMetric (g (i₁ y)) (fun z => F (i₁ y) (z, t z)) y).det) =
        fun y => Real.sqrt ((generatorScreenJacobian (F (i₁ y)) (y, t y))ᵀ *
          g (i₁ y) (F (i₁ y) (y, t y)) * generatorScreenJacobian (F (i₁ y)) (y, t y)).det :=
    funext fun y => congrArg (fun M : Matrix ι ι ℝ => Real.sqrt M.det)
      (hGraph t y (i₁ y) (ht y) (hLater y) (hLaterChart y))
  rw [hFirstEq] at hFirstArea ⊢
  rw [hLaterEq] at hLaterArea ⊢
  exact null_cut_area_le_of_atlas_generator_family hgL hv hgeo hnull hφ hMetricChange hn hDim μ
    D F t i₀ i₁ hLater hDOpen hF hCover hFirstChart hLaterChart hFU hFlow hFamilyChange hTangent
    hRotationFree hNullEnergy hScreenNull hFirstPositive hFirstArea hLaterArea

end Coelestis.GeneralRelativity
