import Coelestis.Electromagnetism.ElectrostaticUniquenessBox
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# EL-18 · Green's first identity for a box in Euclidean three-space

Theory: uniqueness of the electrostatic boundary-value problem. EL-18.1–EL-18.2
(`electrostatic_dirichlet_unique`, `electrostatic_neumann_unique`) take Green's first identity
`∫_Ω (‖∇w‖² + w Δw) = ∮_{∂Ω} w ∂_n w dσ` as the hypothesis `hGreen`, with the surface measure `σ`
and the outward normal supplied by the caller, and the finite field energy as `hEnergy`.
This file discharges both hypotheses when `Ω` is an open rectangular box in
`EuclideanSpace ℝ (Fin 3)`, with Mathlib's Euclidean Laplacian `Δ` and operator norm of the
derivative, exactly in the form EL-18.1–EL-18.2 use.

Setting: `a i < b i` for every coordinate; `Ω = {x | ∀ i, a i < x i < b i}`. The surface measure
`boxSurfaceMeasure a b` is the sum over the six faces of the push-forward of two-dimensional
Lebesgue measure on the open face; this is the area measure of the box surface (edges and corners
carry no area). The outward normal `boxOuterNormal a b` is `±eᵢ` on the open face `xᵢ = bᵢ`
(resp. `xᵢ = aᵢ`); on edges and corners, a set of zero area, it is the sum of the adjacent face
normals. The potential is C² on all of three-space.

Proof sketch: pull `w` back to `Fin 3 → ℝ`; the Euclidean norm of the derivative becomes
`Σᵢ (∂ᵢw)²` (Riesz representation in the standard orthonormal basis) and `Δ` becomes
`Σᵢ ∂ᵢ∂ᵢ` (Mathlib's orthonormal-basis formula for the Laplacian). The volume integrals transfer
because `toLp` preserves volume; the surface integral splits over the six faces, on each of which
the normal is constant. The identity is then EL-18.5, `box_green_first_identity`, proved from
Mathlib's divergence theorem on a box.

Results: `euclidBox_green_first_identity` (the hypothesis `hGreen` of EL-18.1–EL-18.2 holds for
every C² potential), and `euclidBox_dirichlet_unique`, `euclidBox_neumann_unique`: EL-18.1 and
EL-18.2 on a box with no Green-identity and no energy hypothesis.

Not covered: domains other than boxes (Mathlib has no divergence theorem on bounded C¹ domains at
this pin; the same gap blocks EL-02, see the R-EL02 plan), unbounded domains with decay at
infinity, and hence uniqueness for the plane and sphere image problems EL-18.3–EL-18.4.

Catalogue id: EL-18 (proposed EL-18.8–EL-18.10). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped Laplacian

namespace Coelestis.Electromagnetism

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- The open box `{x | ∀ i, a i < x i < b i}` in Euclidean three-space. -/
def euclidOpenBox (a b : Fin 3 → ℝ) : Set 𝔼 :=
  {x | ∀ i, a i < x i ∧ x i < b i}

/-- The open rectangle `Π_{j ≠ i} (a j, b j)` parametrising the two faces normal to `eᵢ`. -/
def boxFaceRect (a b : Fin 3 → ℝ) (i : Fin 3) : Set (Fin 2 → ℝ) :=
  pi univ fun j => Ioo (a (i.succAbove j)) (b (i.succAbove j))

/-- The face point with `i`-th coordinate `c` and remaining coordinates `y`. -/
def boxFaceEmbed (i : Fin 3) (c : ℝ) (y : Fin 2 → ℝ) : 𝔼 :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i c y)

/-- Area measure on the surface of the box: two-dimensional Lebesgue measure on each open face,
pushed forward to Euclidean three-space and summed over the six faces. -/
def boxSurfaceMeasure (a b : Fin 3 → ℝ) : Measure 𝔼 :=
  ∑ i : Fin 3, (Measure.map (boxFaceEmbed i (b i)) (volume.restrict (boxFaceRect a b i)) +
    Measure.map (boxFaceEmbed i (a i)) (volume.restrict (boxFaceRect a b i)))

/-- The `i`-th component of the outward normal: `1` on `xᵢ = bᵢ`, `-1` on `xᵢ = aᵢ`, else `0`. -/
def boxNormalCoeff (a b : Fin 3 → ℝ) (i : Fin 3) (x : 𝔼) : ℝ :=
  if x i = b i then 1 else if x i = a i then -1 else 0

/-- Outward unit normal of the box on its open faces (on edges and corners, a set of zero area,
the sum of the adjacent face normals). -/
def boxOuterNormal (a b : Fin 3 → ℝ) (x : 𝔼) : 𝔼 :=
  ∑ i, boxNormalCoeff a b i x • EuclideanSpace.single i 1

/-! ### Geometry of the box -/

private def boxHomeo : 𝔼 ≃ₜ (Fin 3 → ℝ) := PiLp.homeomorph 2 fun _ : Fin 3 => ℝ

private theorem euclidOpenBox_eq_preimage (a b : Fin 3 → ℝ) :
    euclidOpenBox a b = boxHomeo ⁻¹' pi univ fun i => Ioo (a i) (b i) := by
  ext x
  simp [euclidOpenBox, boxHomeo, PiLp.homeomorph]

private theorem euclidOpenBox_isOpen (a b : Fin 3 → ℝ) : IsOpen (euclidOpenBox a b) := by
  rw [euclidOpenBox_eq_preimage]
  exact (isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).preimage boxHomeo.continuous

private theorem euclidOpenBox_isPreconnected (a b : Fin 3 → ℝ) :
    IsPreconnected (euclidOpenBox a b) := by
  rw [euclidOpenBox_eq_preimage, ← Homeomorph.image_symm]
  exact ((convex_pi fun i _ => convex_Ioo (a i) (b i)).isPreconnected).image _
    boxHomeo.symm.continuous.continuousOn

private theorem euclidOpenBox_closure (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i) :
    closure (euclidOpenBox a b) = boxHomeo ⁻¹' Icc a b := by
  rw [euclidOpenBox_eq_preimage, ← Homeomorph.preimage_closure, closure_pi_set, ← pi_univ_Icc]
  congr 2
  funext i
  exact closure_Ioo (hlt i).ne

private theorem euclidOpenBox_isCompact_closure (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i) :
    IsCompact (closure (euclidOpenBox a b)) := by
  rw [euclidOpenBox_closure a b hlt]
  exact boxHomeo.isCompact_preimage.2 isCompact_Icc

private theorem boxFaceEmbed_apply (i : Fin 3) (c : ℝ) (y : Fin 2 → ℝ) (j : Fin 3) :
    boxFaceEmbed i c y j = Fin.insertNth (α := fun _ => ℝ) i c y j := rfl

private theorem boxFaceEmbed_continuous (i : Fin 3) (c : ℝ) : Continuous (boxFaceEmbed i c) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_const.finInsertNth i continuous_id)

/-- Points of the open faces lie on the frontier of the box. -/
private theorem boxFaceEmbed_mem_frontier (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i) (i : Fin 3)
    {c : ℝ} (hc : c = a i ∨ c = b i) {y : Fin 2 → ℝ} (hy : y ∈ boxFaceRect a b i) :
    boxFaceEmbed i c y ∈ frontier (euclidOpenBox a b) := by
  rw [(euclidOpenBox_isOpen a b).frontier_eq, euclidOpenBox_closure a b hlt]
  refine ⟨?_, fun hx => ?_⟩
  · show Fin.insertNth (α := fun _ => ℝ) i c y ∈ Icc a b
    refine Fin.insertNth_mem_Icc.2 ⟨?_, fun j => ?_, fun j => ?_⟩
    · rcases hc with rfl | rfl
      · exact ⟨le_rfl, (hlt i).le⟩
      · exact ⟨(hlt i).le, le_rfl⟩
    · exact (hy j (mem_univ j)).1.le
    · exact (hy j (mem_univ j)).2.le
  · have hi := hx i
    rw [boxFaceEmbed_apply, Fin.insertNth_apply_same] at hi
    rcases hc with rfl | rfl
    · exact lt_irrefl _ hi.1
    · exact lt_irrefl _ hi.2

/-- On the open face `xᵢ = c` (`c = aᵢ` or `bᵢ`) only the `i`-th normal coefficient survives. -/
private theorem boxNormalCoeff_face (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ)
    {y : Fin 2 → ℝ} (hy : y ∈ boxFaceRect a b i) (j : Fin 3) (hj : j ≠ i) :
    boxNormalCoeff a b j (boxFaceEmbed i c y) = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  have hk := hy k (mem_univ k)
  simp [boxNormalCoeff, boxFaceEmbed_apply, Fin.insertNth_apply_succAbove, hk.2.ne, hk.1.ne']

/-! ### Pull-back to coordinates -/

private def pullback (w : 𝔼 → ℝ) : (Fin 3 → ℝ) → ℝ := fun z => w (WithLp.toLp 2 z)

private def toLpCLE : (Fin 3 → ℝ) ≃L[ℝ] 𝔼 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm

private theorem toLpCLE_apply (z : Fin 3 → ℝ) : toLpCLE z = WithLp.toLp 2 z := rfl

private theorem pullback_contDiff {w : 𝔼 → ℝ} (hw : ContDiff ℝ 2 w) : ContDiff ℝ 2 (pullback w) :=
  hw.comp toLpCLE.contDiff

private theorem toLp_single (i : Fin 3) :
    WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin 3 → ℝ) = EuclideanSpace.single i 1 := by
  rw [PiLp.toLp_single]

/-- Directional derivatives of a pull-back are those of the original function. -/
private theorem fderiv_pullback {w : 𝔼 → ℝ} (hw : Differentiable ℝ w) (z v : Fin 3 → ℝ) :
    fderiv ℝ (pullback w) z v = fderiv ℝ w (WithLp.toLp 2 z) (WithLp.toLp 2 v) := by
  have h : HasFDerivAt (pullback w)
      ((fderiv ℝ w (toLpCLE z)).comp (toLpCLE : (Fin 3 → ℝ) →L[ℝ] 𝔼)) z :=
    (hw _).hasFDerivAt.comp z toLpCLE.hasFDerivAt
  rw [h.fderiv]
  rfl

private theorem boxPartial_pullback {w : 𝔼 → ℝ} (hw : Differentiable ℝ w) (i : Fin 3) :
    boxPartial (pullback w) i = pullback (fun x => fderiv ℝ w x (EuclideanSpace.single i 1)) := by
  funext z
  rw [boxPartial, fderiv_pullback hw, toLp_single]
  rfl

/-- The squared operator norm of a linear functional on `𝔼` is the sum of squares of its values
on the standard basis. -/
private theorem norm_sq_eq_sum (L : 𝔼 →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i, L (EuclideanSpace.single i 1) ^ 2 := by
  set v := (InnerProductSpace.toDual ℝ 𝔼).symm L
  have hn : ‖v‖ = ‖L‖ := (InnerProductSpace.toDual ℝ 𝔼).symm.norm_map L
  have hc : ∀ i, L (EuclideanSpace.single i 1) = v i := by
    intro i
    rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm, EuclideanSpace.inner_single_left]
    simp [v]
  rw [← hn, EuclideanSpace.real_norm_sq_eq]
  simp [hc]

private theorem norm_sq_fderiv_pullback {w : 𝔼 → ℝ} (hw : Differentiable ℝ w) (z : Fin 3 → ℝ) :
    ‖fderiv ℝ w (WithLp.toLp 2 z)‖ ^ 2 = ∑ i, boxPartial (pullback w) i z ^ 2 := by
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [boxPartial_pullback hw]
  rfl

/-- The Euclidean Laplacian is the coordinate Laplacian of the pull-back. -/
private theorem laplacian_pullback {w : 𝔼 → ℝ} (hw : ContDiff ℝ 2 w) (z : Fin 3 → ℝ) :
    (Δ w) (WithLp.toLp 2 z) = boxLaplacian (pullback w) z := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hD : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w (EuclideanSpace.basisFun (Fin 3) ℝ),
    boxLaplacian]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hPi : Differentiable ℝ (fun x => fderiv ℝ w x (EuclideanSpace.single i 1)) :=
    fun x => (hD x).clm_apply (differentiableAt_const _)
  rw [boxPartial_pullback hw1, boxPartial, fderiv_pullback hPi, toLp_single,
    EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply (hD _) (differentiableAt_const _)]
  simp

/-- Volume integrals over the Euclidean box are coordinate integrals over the closed box. -/
private theorem setIntegral_euclidOpenBox (a b : Fin 3 → ℝ) (F : 𝔼 → ℝ) :
    ∫ x in euclidOpenBox a b, F x = ∫ z in Icc a b, F (WithLp.toLp 2 z) := by
  have h := (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding F (euclidOpenBox a b)
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → 𝔼) ⁻¹' euclidOpenBox a b =
      pi univ fun i => Ioo (a i) (b i) := by
    ext z
    simp [euclidOpenBox]
  rw [← h, hpre]
  exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc

/-! ### Surface integral -/

/-- The Green boundary integrand `w ∂_n w`. -/
private def greenIntegrand (a b : Fin 3 → ℝ) (w : 𝔼 → ℝ) (x : 𝔼) : ℝ :=
  w x * fderiv ℝ w x (boxOuterNormal a b x)

private theorem greenIntegrand_eq (a b : Fin 3 → ℝ) (w : 𝔼 → ℝ) (x : 𝔼) :
    greenIntegrand a b w x =
      w x * ∑ j, boxNormalCoeff a b j x * fderiv ℝ w x (EuclideanSpace.single j 1) := by
  simp [greenIntegrand, boxOuterNormal, map_sum, map_smul]

private theorem boxNormalCoeff_measurable (a b : Fin 3 → ℝ) (j : Fin 3) :
    Measurable (boxNormalCoeff a b j) := by
  have hm : Measurable fun x : 𝔼 => x j := (PiLp.continuous_apply 2 _ j).measurable
  exact Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun hm measurable_const) measurable_const measurable_const)

private theorem greenIntegrand_measurable (a b : Fin 3 → ℝ) {w : 𝔼 → ℝ}
    (hw : ContDiff ℝ 2 w) : Measurable (greenIntegrand a b w) := by
  have hD : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by norm_num)
  have hEq : greenIntegrand a b w = fun x =>
      w x * ∑ j, boxNormalCoeff a b j x * fderiv ℝ w x (EuclideanSpace.single j 1) :=
    funext (greenIntegrand_eq a b w)
  rw [hEq]
  exact hw.continuous.measurable.mul (Finset.measurable_sum _ fun j _ =>
    (boxNormalCoeff_measurable a b j).mul (hD.clm_apply continuous_const).measurable)

/-- On the open face `xᵢ = c`, the Green integrand is the `i`-th normal coefficient times
`w ∂ᵢw`. -/
private theorem greenIntegrand_face (a b : Fin 3 → ℝ) {w : 𝔼 → ℝ} (hw : Differentiable ℝ w)
    (i : Fin 3) (c : ℝ) {y : Fin 2 → ℝ} (hy : y ∈ boxFaceRect a b i) :
    greenIntegrand a b w (boxFaceEmbed i c y) =
      boxNormalCoeff a b i (boxFaceEmbed i c y) *
        (pullback w (Fin.insertNth (α := fun _ => ℝ) i c y) *
          boxPartial (pullback w) i (Fin.insertNth (α := fun _ => ℝ) i c y)) := by
  rw [greenIntegrand_eq, Finset.sum_eq_single i
    (fun j _ hj => by rw [boxNormalCoeff_face a b i c hy j hj, zero_mul]) (by simp),
    boxPartial_pullback hw]
  simp only [pullback, boxFaceEmbed]
  ring

private theorem boxFaceRect_measurableSet (a b : Fin 3 → ℝ) (i : Fin 3) :
    MeasurableSet (boxFaceRect a b i) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- Integral of the Green integrand over one open face, with constant normal coefficient `s`. -/
private theorem face_integral (a b : Fin 3 → ℝ) {w : 𝔼 → ℝ} (hw : ContDiff ℝ 2 w)
    (i : Fin 3) (c s : ℝ)
    (hcoeff : ∀ y ∈ boxFaceRect a b i, boxNormalCoeff a b i (boxFaceEmbed i c y) = s) :
    Integrable (greenIntegrand a b w)
        (Measure.map (boxFaceEmbed i c) (volume.restrict (boxFaceRect a b i))) ∧
      ∫ x, greenIntegrand a b w x
          ∂(Measure.map (boxFaceEmbed i c) (volume.restrict (boxFaceRect a b i))) =
        s * ∫ y in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
          pullback w (Fin.insertNth (α := fun _ => ℝ) i c y) *
            boxPartial (pullback w) i (Fin.insertNth (α := fun _ => ℝ) i c y) := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hF := pullback_contDiff hw
  have hFcont : Continuous (pullback w) := hF.continuous
  have hPcont : Continuous (boxPartial (pullback w) i) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).continuous.clm_apply continuous_const)
  have hIns : Continuous fun y : Fin 2 → ℝ => Fin.insertNth (α := fun _ => ℝ) i c y :=
    continuous_const.finInsertNth i continuous_id
  set h : (Fin 2 → ℝ) → ℝ := fun y => pullback w (Fin.insertNth (α := fun _ => ℝ) i c y) *
    boxPartial (pullback w) i (Fin.insertNth (α := fun _ => ℝ) i c y) with hh
  have hcont : Continuous h := (hFcont.comp hIns).mul (hPcont.comp hIns)
  have hEq : EqOn (fun y => greenIntegrand a b w (boxFaceEmbed i c y)) (fun y => s * h y)
      (boxFaceRect a b i) := fun y hy => by
    simp only [hh]
    rw [greenIntegrand_face a b hw1 i c hy, hcoeff y hy]
  have hRmeas := boxFaceRect_measurableSet a b i
  have hRsub : boxFaceRect a b i ⊆ Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i) :=
    fun y hy => ⟨fun j => (hy j (mem_univ j)).1.le, fun j => (hy j (mem_univ j)).2.le⟩
  have hgm : AEMeasurable (boxFaceEmbed i c) (volume.restrict (boxFaceRect a b i)) :=
    (boxFaceEmbed_continuous i c).measurable.aemeasurable
  have hfm := (greenIntegrand_measurable a b hw).aestronglyMeasurable
    (μ := Measure.map (boxFaceEmbed i c) (volume.restrict (boxFaceRect a b i)))
  refine ⟨(integrable_map_measure hfm hgm).2 ?_, ?_⟩
  · have hOn : IntegrableOn (fun y => s * h y) (boxFaceRect a b i) :=
      ((continuous_const.mul hcont).integrableOn_Icc).mono_set hRsub
    exact hOn.congr_fun hEq.symm hRmeas
  · rw [integral_map hgm hfm, setIntegral_congr_fun hRmeas hEq, integral_const_mul]
    congr 1
    exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc

/-- The surface measure lives on the frontier of the box. -/
private theorem boxSurfaceMeasure_restrict_frontier (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i) :
    (boxSurfaceMeasure a b).restrict (frontier (euclidOpenBox a b)) = boxSurfaceMeasure a b := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have hmeas : MeasurableSet {x : 𝔼 | ¬ x ∈ frontier (euclidOpenBox a b)} :=
    isClosed_frontier.measurableSet.compl
  have hface : ∀ (i : Fin 3) (c : ℝ), (c = a i ∨ c = b i) →
      Measure.map (boxFaceEmbed i c) (volume.restrict (boxFaceRect a b i))
        {x : 𝔼 | ¬ x ∈ frontier (euclidOpenBox a b)} = 0 := by
    intro i c hc
    have hgm := (boxFaceEmbed_continuous i c).measurable
    rw [Measure.map_apply hgm hmeas, Measure.restrict_apply (hgm hmeas)]
    convert measure_empty (μ := (volume : Measure (Fin 2 → ℝ)))
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    intro hx hy
    exact hx (boxFaceEmbed_mem_frontier a b hlt i hc hy)
  have hfb (i : Fin 3) := hface i (b i) (Or.inr rfl)
  have hfa (i : Fin 3) := hface i (a i) (Or.inl rfl)
  unfold boxSurfaceMeasure
  rw [Fin.sum_univ_three]
  simp only [add_apply, hfb, hfa, add_zero]

/-- The boundary pairing of EL-18.1–EL-18.2 for the box is the face sum of EL-18.5. -/
private theorem boundaryPairing_euclidBox (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    {w : 𝔼 → ℝ} (hw : ContDiff ℝ 2 w) :
    electrostaticBoundaryPairing (euclidOpenBox a b) (boxSurfaceMeasure a b)
      (boxOuterNormal a b) w = boxBoundaryPairing a b (pullback w) := by
  have hb (i : Fin 3) := face_integral a b hw i (b i) 1 fun y _ => by
    simp [boxNormalCoeff, boxFaceEmbed_apply]
  have ha (i : Fin 3) := face_integral a b hw i (a i) (-1) fun y _ => by
    simp [boxNormalCoeff, boxFaceEmbed_apply, (hlt i).ne]
  have hI (i : Fin 3) := (hb i).1.add_measure (ha i).1
  unfold electrostaticBoundaryPairing
  rw [boxSurfaceMeasure_restrict_frontier a b hlt]
  change ∫ x, greenIntegrand a b w x ∂boxSurfaceMeasure a b = _
  unfold boxSurfaceMeasure boxBoundaryPairing
  rw [Fin.sum_univ_three, Fin.sum_univ_three,
    integral_add_measure ((hI 0).add_measure (hI 1)) (hI 2),
    integral_add_measure (hI 0) (hI 1),
    integral_add_measure (hb 0).1 (ha 0).1, integral_add_measure (hb 1).1 (ha 1).1,
    integral_add_measure (hb 2).1 (ha 2).1,
    (hb 0).2, (ha 0).2, (hb 1).2, (ha 1).2, (hb 2).2, (ha 2).2]
  simp only [pullback]
  ring

/-! ### Results -/

/-- Green's first identity on a box in Euclidean three-space: the hypothesis `hGreen` of
EL-18.1–EL-18.2 holds for every C² potential, with the box's area measure and outward normal. -/
theorem euclidBox_green_first_identity (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    (w : 𝔼 → ℝ) (hw : ContDiff ℝ 2 w) :
    electrostaticGreenIdentity (euclidOpenBox a b) (boxSurfaceMeasure a b)
      (boxOuterNormal a b) w := by
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hBox := box_green_first_identity a b (fun i => (hlt i).le) (pullback w)
    (pullback_contDiff hw)
  unfold electrostaticGreenIdentity
  rw [boundaryPairing_euclidBox a b hlt hw, setIntegral_euclidOpenBox,
    setIntegral_euclidOpenBox]
  simp_rw [norm_sq_fderiv_pullback hw1, laplacian_pullback hw]
  exact hBox

private theorem euclidOpenBox_frontier_nonempty (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i) :
    (frontier (euclidOpenBox a b)).Nonempty := by
  refine ⟨boxFaceEmbed 0 (a 0) fun j => (a (Fin.succAbove 0 j) + b (Fin.succAbove 0 j)) / 2,
    boxFaceEmbed_mem_frontier a b hlt 0 (Or.inl rfl) fun j _ => ?_⟩
  have := hlt (Fin.succAbove 0 j)
  constructor <;> linarith

private theorem energy_integrableOn (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    {w : 𝔼 → ℝ} (hw : ContDiff ℝ 2 w) :
    IntegrableOn (fun x => ‖fderiv ℝ w x‖ ^ 2) (euclidOpenBox a b) :=
  (((hw.continuous_fderiv (by norm_num)).norm.pow 2).continuousOn.integrableOn_compact
    (euclidOpenBox_isCompact_closure a b hlt)).mono_set subset_closure

/-- EL-18.1 on a box: equal Laplacians inside and equal values on the boundary give equal
potentials on the closed box. No Green-identity or energy hypothesis remains. -/
theorem euclidBox_dirichlet_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    {u v : 𝔼 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (Δ u) (Δ v) (euclidOpenBox a b))
    (hData : EqOn u v (frontier (euclidOpenBox a b))) :
    EqOn u v (closure (euclidOpenBox a b)) :=
  electrostatic_dirichlet_unique (euclidOpenBox_isOpen a b) (euclidOpenBox_isPreconnected a b)
    (euclidOpenBox_frontier_nonempty a b hlt) hu hv hSource hData
    (energy_integrableOn a b hlt (hu.sub hv))
    (euclidBox_green_first_identity a b hlt _ (hu.sub hv))

/-- EL-18.2 on a box: equal Laplacians inside and equal outward normal derivatives on the
boundary give potentials differing by a constant on the closed box. No Green-identity or energy
hypothesis remains. -/
theorem euclidBox_neumann_unique (a b : Fin 3 → ℝ) (hlt : ∀ i, a i < b i)
    {u v : 𝔼 → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hSource : EqOn (Δ u) (Δ v) (euclidOpenBox a b))
    (hData : ∀ x ∈ frontier (euclidOpenBox a b),
      fderiv ℝ u x (boxOuterNormal a b x) = fderiv ℝ v x (boxOuterNormal a b x)) :
    ∃ c : ℝ, EqOn (u - v) (fun _ => c) (closure (euclidOpenBox a b)) :=
  electrostatic_neumann_unique (euclidOpenBox_isOpen a b) (euclidOpenBox_isPreconnected a b)
    hu hv hSource hData (energy_integrableOn a b hlt (hu.sub hv))
    (euclidBox_green_first_identity a b hlt _ (hu.sub hv))

end Coelestis.Electromagnetism
