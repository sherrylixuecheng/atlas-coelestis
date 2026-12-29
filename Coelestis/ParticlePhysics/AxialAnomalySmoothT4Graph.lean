import Coelestis.ParticlePhysics.AxialAnomalyT4CellL2
import CoelestisShared.ParticlePhysics.AxialAnomalySmoothT4Graph

/-!
# The full smooth twisted-periodic core of the four-torus Dirac operator

Catalogue id: PP-63, related parent PP-10. Written by GPT-6.2 Sol medium.
We reuse the planar Dirac symmetry and the product-core essential self-adjointness
proved in the PP-10 component files by Claude Opus 5.5 medium.

On two rectangular magnetic tori with positive lengths and positive quantized flux on
both planes, the full jointly smooth, twisted-periodic Dirac graph has the same closure as
the graph from finite sums of tensor products. The coordinate derivatives remain jointly
continuous by the chain rule, giving square integrability of each field and its Dirac
image on the compact cell. The two-dimensional integration-by-parts identities apply
on fixed-coordinate slices and pass to the cell inner product by Fubini. The resulting
smooth graph lies in the adjoint graph of the essentially self-adjoint product restriction.
Every product graph pair lies in the smooth graph, giving the reverse inclusion after
closure. The construction uses the constant-field Landau gauge and positive quantized
flux on each plane from the existing product-core theorem.
-/

set_option autoImplicit false

open MeasureTheory LinearPMap
open scoped TensorProduct ComplexConjugate LinearPMap

namespace Coelestis.ParticlePhysics

noncomputable section

private abbrev Plane := ℝ × ℝ

variable {K₁ L₀ L₁ K₂ L₂ L₃ : ℝ} {f : Field4}

private def firstSlice (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (j : Fin 2) (q : Plane) : TorusSpinor K₁ L₀ L₁ := by
  let component (i : Fin 2) : torusSmooth K₁ L₀ L₁ :=
    ⟨fun x y => f ((i, x, y), (j, q)),
      (hf.smooth i j).comp (contDiff_id.prodMk contDiff_const),
      fun x y => hf.periodicFirst i j (x, y) q,
      fun x y => hf.twistedFirst i j (x, y) q⟩
  exact (component 0, component 1)

private theorem firstSlice_value (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (i j : Fin 2) (p q : Plane) :
    spinorFun K₁ L₀ L₁ (firstSlice hf j q) (i, p) = f ((i, p), (j, q)) := by
  fin_cases i <;> rfl

private theorem firstSlice_dirac_value (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (i j : Fin 2) (p q : Plane) :
    spinorFun K₁ L₀ L₁ (smoothDirac K₁ L₀ L₁ (firstSlice hf j q)) (i, p) =
      torusDirac K₁ (fun a x y => f ((a, x, y), (j, q))) i p.1 p.2 := by
  rw [show (i, p) = (i, p.1, p.2) by rfl, spinorFun_dirac]
  refine congrArg (fun ψ => torusDirac K₁ ψ i p.1 p.2) ?_
  funext a x y
  exact firstSlice_value hf a j (x, y) q

private theorem spinorDensity_eq_component_sum {K Lx Ly : ℝ} (u v : TorusSpinor K Lx Ly)
    (p : Plane) :
    spinorDensity u v p =
      ∑ i : Fin 2, conj (spinorFun K Lx Ly u (i, p)) * spinorFun K Lx Ly v (i, p) := by
  rw [Fin.sum_univ_two]
  rfl

private theorem continuous_first_slice_derivative {F : Plane × Plane → ℂ}
    (hF : ContDiff ℝ 1 F) (w : Plane) :
    Continuous (fun p : Plane × Plane => fderiv ℝ (fun x : Plane => F (x, p.2)) p.1 w) := by
  have hEq (p : Plane × Plane) :
      fderiv ℝ (fun x : Plane => F (x, p.2)) p.1 w = fderiv ℝ F p (w, 0) := by
    have hDeriv := (hF.differentiable one_ne_zero).differentiableAt (x := p)
    have hPath : HasFDerivAt (fun x : Plane => (x, p.2))
        (ContinuousLinearMap.inl ℝ Plane Plane) p.1 := hasFDerivAt_prodMk_left p.1 p.2
    have hComp := hDeriv.hasFDerivAt.comp p.1 hPath
    change HasFDerivAt (fun x : Plane => F (x, p.2))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ Plane Plane)) p.1 at hComp
    rw [hComp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  simpa only [hEq] using
    ((hF.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := (w, (0 : Plane)))))

private theorem continuous_second_slice_derivative {F : Plane × Plane → ℂ}
    (hF : ContDiff ℝ 1 F) (w : Plane) :
    Continuous (fun p : Plane × Plane => fderiv ℝ (fun x : Plane => F (p.1, x)) p.2 w) := by
  have hEq (p : Plane × Plane) :
      fderiv ℝ (fun x : Plane => F (p.1, x)) p.2 w = fderiv ℝ F p (0, w) := by
    have hDeriv := (hF.differentiable one_ne_zero).differentiableAt (x := p)
    have hPath : HasFDerivAt (fun x : Plane => (p.1, x))
        (ContinuousLinearMap.inr ℝ Plane Plane) p.2 := hasFDerivAt_prodMk_right p.1 p.2
    have hComp := hDeriv.hasFDerivAt.comp p.2 hPath
    change HasFDerivAt (fun x : Plane => F (p.1, x))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Plane Plane)) p.2 at hComp
    rw [hComp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  simpa only [hEq] using
    ((hF.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := ((0 : Plane), w))))

private theorem cell4_integrable_of_continuous {F : Plane × Plane → ℂ} (hF : Continuous F) :
    Integrable F ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) := by
  change Integrable F
    (((volume : Measure Plane).restrict (torusCell L₀ L₁)).prod
      ((volume : Measure Plane).restrict (torusCell L₂ L₃)))
  rw [Measure.prod_restrict]
  exact hF.continuousOn.integrableOn_compact (isCompact_torusCell.prod isCompact_torusCell)

private theorem cell4_memLp_of_continuous {F : Plane × Plane → ℂ} (hF : Continuous F) :
    MemLp F 2 ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) := by
  change MemLp F 2
    (((volume : Measure Plane).restrict (torusCell L₀ L₁)).prod
      ((volume : Measure Plane).restrict (torusCell L₂ L₃)))
  rw [Measure.prod_restrict]
  obtain ⟨C, hC⟩ := (isCompact_torusCell.prod isCompact_torusCell).exists_bound_of_continuousOn
    hF.continuousOn
  let _ : IsFiniteMeasure (((volume : Measure Plane).prod (volume : Measure Plane)).restrict
      (torusCell L₀ L₁ ×ˢ torusCell L₂ L₃)) := by
    rw [← Measure.prod_restrict]
    change IsFiniteMeasure ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))
    infer_instance
  exact MemLp.of_bound hF.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_torusCell.prod measurableSet_torusCell)).2
      (Filter.Eventually.of_forall hC))

private theorem continuous_first_dirac (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (i j : Fin 2) :
    Continuous (fun p : Plane × Plane =>
      torusDirac K₁ (fun a x y => f ((a, x, y), (j, p.2))) i p.1.1 p.1.2) := by
  unfold torusDirac
  apply continuous_finsetSum
  intro a _
  have hSmooth := (hf.smooth a j).of_le (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) by
    exact_mod_cast le_top)
  have hFirst := continuous_first_slice_derivative hSmooth (1, 0)
  have hSecond := continuous_first_slice_derivative hSmooth (0, 1)
  have hField := hSmooth.continuous
  have hCoord : Continuous (fun p : Plane × Plane => ((↑(K₁ * p.1.1)) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.comp continuous_fst))
  dsimp only [momentumX, momentumY, partialX, partialY, Function.uncurry]
  exact (continuous_const.mul (continuous_const.mul hFirst)).add
    (continuous_const.mul ((continuous_const.mul hSecond).sub (hCoord.mul hField)))

private theorem continuous_second_dirac (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (i j : Fin 2) :
    Continuous (fun p : Plane × Plane =>
      torusDirac K₂ (fun a x y => f ((i, p.1), (a, x, y))) j p.2.1 p.2.2) := by
  unfold torusDirac
  apply continuous_finsetSum
  intro a _
  have hSmooth := (hf.smooth i a).of_le (show (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞)) by
    exact_mod_cast le_top)
  have hFirst := continuous_second_slice_derivative hSmooth (1, 0)
  have hSecond := continuous_second_slice_derivative hSmooth (0, 1)
  have hField := hSmooth.continuous
  have hCoord : Continuous (fun p : Plane × Plane => ((↑(K₂ * p.2.1)) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.comp continuous_snd))
  dsimp only [momentumX, momentumY, partialX, partialY, Function.uncurry]
  exact (continuous_const.mul (continuous_const.mul hFirst)).add
    (continuous_const.mul ((continuous_const.mul hSecond).sub (hCoord.mul hField)))

private theorem continuous_dirac4Field (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (i j : Fin 2) :
    Continuous (fun p : Plane × Plane => dirac4Field K₁ K₂ f ((i, p.1), (j, p.2))) :=
  (continuous_first_dirac hf i j).add (continuous_const.mul (continuous_second_dirac hf i j))

private def smoothField4ToL2 (f : Field4)
    (hf : ∀ i j : Fin 2, Continuous (fun p : Plane × Plane => f ((i, p.1), (j, p.2)))) :
    CellL2Four L₀ L₁ L₂ L₃ :=
  restrictT4Field f fun i j => cell4_memLp_of_continuous (hf i j)

private theorem inner_smoothField4ToL2 (f g : Field4)
    (hf : ∀ i j : Fin 2, Continuous (fun p : Plane × Plane => f ((i, p.1), (j, p.2))))
    (hg : ∀ i j : Fin 2, Continuous (fun p : Plane × Plane => g ((i, p.1), (j, p.2)))) :
    inner ℂ (smoothField4ToL2 (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃) f hf)
        (smoothField4ToL2 g hg) =
      ∑ ij : Fin 2 × Fin 2, ∫ p : Plane × Plane,
        conj (f ((ij.1, p.1), (ij.2, p.2))) * g ((ij.1, p.1), (ij.2, p.2))
          ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (cell4_memLp_of_continuous (hf ij.1 ij.2)),
    MemLp.coeFn_toLp (cell4_memLp_of_continuous (hg ij.1 ij.2))] with p hF hG
  change inner ℂ
      ((cell4_memLp_of_continuous (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃)
        (hf ij.1 ij.2)).toLp _ p)
      ((cell4_memLp_of_continuous (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃)
        (hg ij.1 ij.2)).toLp _ p) = _
  rw [hF, hG, RCLike.inner_apply']

private theorem planarComponent_mem_smooth {K Lx Ly : ℝ} (u : TorusL2 K Lx Ly) (i : Fin 2) :
    (fun x y => l2SpinorFun K Lx Ly u (i, x, y)) ∈ torusSmooth K Lx Ly := by
  fin_cases i
  · exact u.1.2
  · exact u.2.2

private theorem t4Field_fullSmooth (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ (t4Field K₁ L₀ L₁ K₂ L₂ L₃ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    have hR : t4Field K₁ L₀ L₁ K₂ L₂ L₃ (u ⊗ₜ v) =
        fun p => l2SpinorFun K₁ L₀ L₁ u p.1 * l2SpinorFun K₂ L₂ L₃ v p.2 := funTensor_tmul _ _ u v
    rw [hR]
    constructor
    · intro i j
      exact ((planarComponent_mem_smooth u i).1.comp contDiff_fst).mul
        ((planarComponent_mem_smooth v j).1.comp contDiff_snd)
    · intro i j p q
      simpa only using congrArg (fun z : ℂ => z * l2SpinorFun K₂ L₂ L₃ v (j, q))
        ((planarComponent_mem_smooth u i).2.1 p.1 p.2)
    · intro i j p q
      simpa only [mul_assoc] using congrArg (fun z : ℂ => z * l2SpinorFun K₂ L₂ L₃ v (j, q))
        ((planarComponent_mem_smooth u i).2.2 p.1 p.2)
    · intro i j p q
      simpa only using congrArg (fun z : ℂ => l2SpinorFun K₁ L₀ L₁ u (i, p) * z)
        ((planarComponent_mem_smooth v j).2.1 q.1 q.2)
    · intro i j p q
      simpa only [mul_left_comm] using
        congrArg (fun z : ℂ => l2SpinorFun K₁ L₀ L₁ u (i, p) * z)
          ((planarComponent_mem_smooth v j).2.2 q.1 q.2)
  | add u v hU hV =>
    rw [_root_.map_add]
    constructor
    · intro i j
      exact (hU.smooth i j).add (hV.smooth i j)
    · intro i j p q
      simp only [Pi.add_apply, hU.periodicFirst i j p q, hV.periodicFirst i j p q]
    · intro i j p q
      simp only [Pi.add_apply, hU.twistedFirst i j p q, hV.twistedFirst i j p q, mul_add]
    · intro i j p q
      simp only [Pi.add_apply, hU.periodicSecond i j p q, hV.periodicSecond i j p q]
    · intro i j p q
      simp only [Pi.add_apply, hU.twistedSecond i j p q, hV.twistedSecond i j p q, mul_add]

private theorem smoothField4ToL2_eq_t4Embed
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) (f : Field4)
    (hf : ∀ i j : Fin 2, Continuous (fun p : Plane × Plane => f ((i, p.1), (j, p.2))))
    (hEq : f = t4Field K₁ L₀ L₁ K₂ L₂ L₃ w) :
    smoothField4ToL2 f hf = t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w := by
  subst f
  refine PiLp.ext fun ij => Lp.ext ?_
  exact (MemLp.coeFn_toLp (cell4_memLp_of_continuous (hf ij.1 ij.2))).trans
    (t4Embed_coeFn w ij).symm

private theorem product_dirac_pair_mem_fullSmoothGraph
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (w : TorusL2 K₁ L₀ L₁ ⊗[ℂ] TorusL2 K₂ L₂ L₃) :
    (t4Embed K₁ L₀ L₁ K₂ L₂ L₃ w,
      t4Embed K₁ L₀ L₁ K₂ L₂ L₃
        (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃) w)) ∈
      smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂) := by
  let hf := t4Field_fullSmooth w
  refine ⟨t4Field K₁ L₀ L₁ K₂ L₂ L₃ w, hf,
    fun i j => cell4_memLp_of_continuous ((hf.smooth i j).continuous),
    fun i j => cell4_memLp_of_continuous (continuous_dirac4Field hf i j), Prod.ext ?_ ?_⟩
  · exact (smoothField4ToL2_eq_t4Embed w _ (fun i j => (hf.smooth i j).continuous) rfl).symm
  · exact (smoothField4ToL2_eq_t4Embed _ _ (continuous_dirac4Field hf)
      (t4Field_dirac4 w).symm).symm

private theorem closure_eq_graph_from_pairing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →ₗ.[ℂ] H} {S : Set (H × H)}
    (hT : T.IsEssentiallySelfAdjoint) (hCore : (T.graph : Set (H × H)) ⊆ S)
    (hPair : ∀ x y, (x, y) ∈ S → ∀ z : T.domain,
      inner ℂ y (z : H) = inner ℂ x (T z)) :
    _root_.closure S = (T.closure.graph : Set (H × H)) := by
  have hAdj : T† = T.closure := by
    rw [← hT.isUnbounded.adjoint_closure_eq_adjoint]
    exact hT
  have hUpper : S ⊆ (T.closure.graph : Set (H × H)) := by
    rintro ⟨x, y⟩ hxy
    have h := hPair x y hxy
    have hx : x ∈ T†.domain := mem_adjoint_domain_of_exists x ⟨y, h⟩
    rw [← hAdj]
    exact (T†).mem_graph_iff.mpr ⟨⟨x, hx⟩, rfl, adjoint_apply_eq hT.hasDenseDomain _ h⟩
  apply Set.Subset.antisymm
  · exact closure_minimal hUpper (IsSelfAdjoint.isClosed hT)
  · have h := _root_.closure_mono hCore
    rwa [← Submodule.topologicalClosure_coe, hT.isClosable.graph_closure_eq_closure_graph] at h

private theorem first_summand_symmetric_integral (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (u v : Plane → TorusSpinor K₁ L₀ L₁)
    (hU : Integrable (fun p : Plane × Plane =>
      spinorDensity (smoothDirac K₁ L₀ L₁ (u p.2)) (v p.2) p.1)
      ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)))
    (hV : Integrable (fun p : Plane × Plane =>
      spinorDensity (u p.2) (smoothDirac K₁ L₀ L₁ (v p.2)) p.1)
      ((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))) :
    ∫ p : Plane × Plane, spinorDensity (smoothDirac K₁ L₀ L₁ (u p.2)) (v p.2) p.1
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) =
      ∫ p : Plane × Plane, spinorDensity (u p.2) (smoothDirac K₁ L₀ L₁ (v p.2)) p.1
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) := by
  rw [integral_prod_symm _ hU, integral_prod_symm _ hV]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
    spinorInner_dirac hL₀ hL₁ (u q) (v q))

private def firstDiracField (K : ℝ) (f : Field4) : Field4 := fun p =>
  torusDirac K (fun a x y => f ((a, x, y), p.2)) p.1.1 p.1.2.1 p.1.2.2

private def secondDiracField (K : ℝ) (f : Field4) : Field4 := fun p =>
  torusDirac K (fun a x y => f (p.1, (a, x, y))) p.2.1 p.2.2.1 p.2.2.2

private theorem firstDirac_slicePair {g : Field4}
    (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (hg : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ g) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (j : Fin 2) :
    (∑ i : Fin 2, ∫ p : Plane × Plane,
      conj (firstDiracField K₁ f ((i, p.1), (j, p.2))) * g ((i, p.1), (j, p.2))
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))) =
    ∑ i : Fin 2, ∫ p : Plane × Plane,
      conj (f ((i, p.1), (j, p.2))) * firstDiracField K₁ g ((i, p.1), (j, p.2))
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) := by
  let μ := (cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)
  let A (i : Fin 2) (p : Plane × Plane) :=
    conj (firstDiracField K₁ f ((i, p.1), (j, p.2))) * g ((i, p.1), (j, p.2))
  let B (i : Fin 2) (p : Plane × Plane) :=
    conj (f ((i, p.1), (j, p.2))) * firstDiracField K₁ g ((i, p.1), (j, p.2))
  have hA (i : Fin 2) : Integrable (A i) μ :=
    cell4_integrable_of_continuous
      ((Complex.continuous_conj.comp (continuous_first_dirac hf i j)).mul (hg.smooth i j).continuous)
  have hB (i : Fin 2) : Integrable (B i) μ :=
    cell4_integrable_of_continuous
      ((Complex.continuous_conj.comp (hf.smooth i j).continuous).mul (continuous_first_dirac hg i j))
  have hDensityA (p : Plane × Plane) :
      (∑ i : Fin 2, A i p) =
        spinorDensity (smoothDirac K₁ L₀ L₁ (firstSlice hf j p.2)) (firstSlice hg j p.2) p.1 := by
    rw [spinorDensity_eq_component_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [A, firstDiracField, firstSlice_value, firstSlice_dirac_value]
  have hDensityB (p : Plane × Plane) :
      (∑ i : Fin 2, B i p) =
        spinorDensity (firstSlice hf j p.2) (smoothDirac K₁ L₀ L₁ (firstSlice hg j p.2)) p.1 := by
    rw [spinorDensity_eq_component_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, firstDiracField, firstSlice_value, firstSlice_dirac_value]
  change (∑ i : Fin 2, ∫ p, A i p ∂μ) = ∑ i : Fin 2, ∫ p, B i p ∂μ
  rw [← integral_finsetSum _ (fun i _ => hA i), ← integral_finsetSum _ (fun i _ => hB i)]
  simp only [hDensityA, hDensityB]
  exact first_summand_symmetric_integral hL₀ hL₁ (firstSlice hf j) (firstSlice hg j)
    (by simpa only [hDensityA] using integrable_finsetSum Finset.univ (fun i _ => hA i))
    (by simpa only [hDensityB] using integrable_finsetSum Finset.univ (fun i _ => hB i))

private def swapField (f : Field4) : Field4 := fun p => f p.swap

private theorem swapField_smooth (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f) :
    SmoothTwistedField4 K₂ L₂ L₃ K₁ L₀ L₁ (swapField f) := by
  exact ⟨fun i j => (hf.smooth j i).comp (contDiff_snd.prodMk contDiff_fst),
    fun i j p q => hf.periodicSecond j i q p, fun i j p q => hf.twistedSecond j i q p,
    fun i j p q => hf.periodicFirst j i q p, fun i j p q => hf.twistedFirst j i q p⟩

private theorem secondDirac_slicePair {g : Field4}
    (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (hg : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ g) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃)
    (i : Fin 2) :
    (∑ j : Fin 2, ∫ p : Plane × Plane,
      conj (secondDiracField K₂ f ((i, p.1), (j, p.2))) * g ((i, p.1), (j, p.2))
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃))) =
    ∑ j : Fin 2, ∫ p : Plane × Plane,
      conj (f ((i, p.1), (j, p.2))) * secondDiracField K₂ g ((i, p.1), (j, p.2))
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) := by
  have h := firstDirac_slicePair (swapField_smooth hf) (swapField_smooth hg) hL₂ hL₃ i
  have hA (j : Fin 2) : (∫ p : Plane × Plane,
    conj (firstDiracField K₂ (swapField f) ((j, p.1), (i, p.2))) * swapField g ((j, p.1), (i, p.2))
      ∂((cellMeasure L₂ L₃).prod (cellMeasure L₀ L₁))) =
    ∫ p : Plane × Plane,
      conj (secondDiracField K₂ f ((i, p.1), (j, p.2))) * g ((i, p.1), (j, p.2))
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) :=
    integral_prod_swap (fun p =>
      conj (secondDiracField K₂ f ((i, p.1), (j, p.2))) * g ((i, p.1), (j, p.2)))
  have hB (j : Fin 2) : (∫ p : Plane × Plane,
    conj (swapField f ((j, p.1), (i, p.2))) * firstDiracField K₂ (swapField g) ((j, p.1), (i, p.2))
      ∂((cellMeasure L₂ L₃).prod (cellMeasure L₀ L₁))) =
    ∫ p : Plane × Plane,
      conj (f ((i, p.1), (j, p.2))) * secondDiracField K₂ g ((i, p.1), (j, p.2))
        ∂((cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)) :=
    integral_prod_swap (fun p =>
      conj (f ((i, p.1), (j, p.2))) * secondDiracField K₂ g ((i, p.1), (j, p.2)))
  simpa only [hA, hB] using h

private theorem conj_chiralSign (i : Fin 2) : conj (chiralSign i) = chiralSign i := by
  fin_cases i <;> simp [chiralSign]

set_option maxHeartbeats 800000 in
private theorem fullSmoothDirac4_pairing {g : Field4}
    (hf : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ f)
    (hg : SmoothTwistedField4 K₁ L₀ L₁ K₂ L₂ L₃ g)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) :
    inner ℂ (smoothField4ToL2 (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃)
        (dirac4Field K₁ K₂ f) (continuous_dirac4Field hf))
      (smoothField4ToL2 g (fun i j => (hg.smooth i j).continuous)) =
    inner ℂ (smoothField4ToL2 (L₀ := L₀) (L₁ := L₁) (L₂ := L₂) (L₃ := L₃)
        f (fun i j => (hf.smooth i j).continuous))
      (smoothField4ToL2 (dirac4Field K₁ K₂ g) (continuous_dirac4Field hg)) := by
  let μ := (cellMeasure L₀ L₁).prod (cellMeasure L₂ L₃)
  let u (ij : Fin 2 × Fin 2) (p : Plane × Plane) := ((ij.1, p.1), (ij.2, p.2))
  let A (ij : Fin 2 × Fin 2) (p : Plane × Plane) := conj (firstDiracField K₁ f (u ij p)) * g (u ij p)
  let B (ij : Fin 2 × Fin 2) (p : Plane × Plane) := conj (f (u ij p)) * firstDiracField K₁ g (u ij p)
  let C (ij : Fin 2 × Fin 2) (p : Plane × Plane) := conj (secondDiracField K₂ f (u ij p)) * g (u ij p)
  let D (ij : Fin 2 × Fin 2) (p : Plane × Plane) := conj (f (u ij p)) * secondDiracField K₂ g (u ij p)
  have hA (ij) : Integrable (A ij) μ := cell4_integrable_of_continuous
    ((Complex.continuous_conj.comp (continuous_first_dirac hf ij.1 ij.2)).mul
      (hg.smooth ij.1 ij.2).continuous)
  have hB (ij) : Integrable (B ij) μ := cell4_integrable_of_continuous
    ((Complex.continuous_conj.comp (hf.smooth ij.1 ij.2).continuous).mul
      (continuous_first_dirac hg ij.1 ij.2))
  have hC (ij) : Integrable (C ij) μ := cell4_integrable_of_continuous
    ((Complex.continuous_conj.comp (continuous_second_dirac hf ij.1 ij.2)).mul
      (hg.smooth ij.1 ij.2).continuous)
  have hD (ij) : Integrable (D ij) μ := cell4_integrable_of_continuous
    ((Complex.continuous_conj.comp (hf.smooth ij.1 ij.2).continuous).mul
      (continuous_second_dirac hg ij.1 ij.2))
  have hL (ij) : (∫ p, conj (dirac4Field K₁ K₂ f (u ij p)) * g (u ij p) ∂μ) =
      (∫ p, A ij p ∂μ) + chiralSign ij.1 * ∫ p, C ij p ∂μ := by
    have hIntegrand (p) : conj (dirac4Field K₁ K₂ f (u ij p)) * g (u ij p) =
        A ij p + chiralSign ij.1 * C ij p := by
      simp only [dirac4Field, A, C, firstDiracField, secondDiracField, u,
        _root_.map_add, _root_.map_mul, conj_chiralSign]
      ring
    simp only [hIntegrand, integral_add (hA ij) ((hC ij).const_mul (chiralSign ij.1)),
      integral_const_mul]
  have hR (ij) : (∫ p, conj (f (u ij p)) * dirac4Field K₁ K₂ g (u ij p) ∂μ) =
      (∫ p, B ij p ∂μ) + chiralSign ij.1 * ∫ p, D ij p ∂μ := by
    have hIntegrand (p) : conj (f (u ij p)) * dirac4Field K₁ K₂ g (u ij p) =
        B ij p + chiralSign ij.1 * D ij p := by
      simp only [dirac4Field, B, D, firstDiracField, secondDiracField, u]
      ring
    simp only [hIntegrand, integral_add (hB ij) ((hD ij).const_mul (chiralSign ij.1)),
      integral_const_mul]
  rw [inner_smoothField4ToL2, inner_smoothField4ToL2]
  change (∑ ij, ∫ p, conj (dirac4Field K₁ K₂ f (u ij p)) * g (u ij p) ∂μ) =
    ∑ ij, ∫ p, conj (f (u ij p)) * dirac4Field K₁ K₂ g (u ij p) ∂μ
  simp only [hL, hR, Finset.sum_add_distrib]
  congr 1
  · simp only [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun j _ => firstDirac_slicePair hf hg hL₀ hL₁ j
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (chiralSign i * ·)
      (secondDirac_slicePair hf hg hL₂ hL₃ i)

/-- Essential self-adjointness of the product restriction suffices for the full smooth
graph core. The integration-by-parts argument is independent of the flux signs. -/
theorem smooth_twisted_torus_dirac_graph_closure_of_esa
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hESA : (transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁)
      (l2Dirac K₂ L₂ L₃)) (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).IsEssentiallySelfAdjoint) :
    _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) =
      ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.graph :
          Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃)) := by
  let D := dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃)
  let E := t4Embed K₁ L₀ L₁ K₂ L₂ L₃
  let T := transportOp D E
  change _ = (T.closure.graph : Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃))
  refine closure_eq_graph_from_pairing hESA ?_ ?_
  · intro xy hxy
    obtain ⟨z, rfl⟩ := T.mem_graph_iff'.mp hxy
    obtain ⟨w, hZ, hDZ⟩ := transportOp_apply' D E z
    change ((z : CellL2Four L₀ L₁ L₂ L₃), T z) ∈ smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)
    rw [hZ, hDZ]
    exact product_dirac_pair_mem_fullSmoothGraph w
  · intro x y hxy z
    obtain ⟨f, hf, _, _, hPair⟩ := hxy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    obtain ⟨w, hZ, hDZ⟩ := transportOp_apply' D E z
    let hg := t4Field_fullSmooth w
    have hL (n : ℝ) [Fact (0 < n)] : 0 ≤ n := (Fact.out : 0 < n).le
    have hEq := fullSmoothDirac4_pairing hf hg (hL L₀) (hL L₁) (hL L₂) (hL L₃)
    have hField := smoothField4ToL2_eq_t4Embed w _ (fun i j => (hg.smooth i j).continuous) rfl
    have hDirac := smoothField4ToL2_eq_t4Embed _ _ (continuous_dirac4Field hg)
      (t4Field_dirac4 w).symm
    rw [hField, hDirac] at hEq
    rw [hZ, hDZ]
    exact hEq

/-- The closure of the full smooth twisted-periodic differential graph equals the graph
of the closure of the product Dirac restriction at positive quantized planar flux. -/
theorem smooth_twisted_torus_dirac_graph_closure
    [Fact (0 < L₀)] [Fact (0 < L₁)] [Fact (0 < L₂)] [Fact (0 < L₃)]
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hFlux₁ : K₁ * L₀ * L₁ = 2 * Real.pi * N₁) (hFlux₂ : K₂ * L₂ * L₃ = 2 * Real.pi * N₂) :
    _root_.closure (smoothTwistedT4Graph K₁ L₀ L₁ K₂ L₂ L₃ (dirac4Field K₁ K₂)) =
      ((transportOp (dirac4 (l2Dirac K₁ L₀ L₁) (l2Chirality K₁ L₀ L₁) (l2Dirac K₂ L₂ L₃))
        (t4Embed K₁ L₀ L₁ K₂ L₂ L₃)).closure.graph :
          Set (CellL2Four L₀ L₁ L₂ L₃ × CellL2Four L₀ L₁ L₂ L₃)) := by
  exact smooth_twisted_torus_dirac_graph_closure_of_esa
    (torus_four_dim_cell_zero_modes hK₁ hK₂ N₁ N₂ hN₁ hN₂ hFlux₁ hFlux₂).1

end

end Coelestis.ParticlePhysics
