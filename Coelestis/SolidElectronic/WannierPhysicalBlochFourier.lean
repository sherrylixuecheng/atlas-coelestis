import Coelestis.SolidElectronic.WannierPhysicalCellLocalization
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# BS-15 · Hilbert-valued Bloch Fourier transform

On a unit Brillouin torus, the inverse Bloch transform has cell coefficients
given by Bochner Fourier integrals with positive lattice phase. The
Hilbert-space construction uses the scalar Fourier basis and an orthonormal
basis of the cell space. It can be composed with spatial cell decomposition.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eq. (1) and its inverse Bloch
integral, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open MeasureTheory

-- Match the normalized measure in Mathlib's torus Fourier basis.
noncomputable local instance physicalBlochFourierMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance physicalBlochFourierProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Complex Set Filter MeasureTheory UnitAddTorus
open scoped Classical InnerProduct Topology

/-- A Bloch section with the character of a single physical cell. -/
noncomputable def wannierBlochCellMode {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (R : d → ℤ) (v : E) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp 2 volume ℂ
    ⟨fun t => mFourier (-R) t • v, (mFourier (-R)).continuous.smul continuous_const⟩

/-- A translate of a continuous Bloch section in periodic gauge. -/
noncomputable def wannierBlochSectionTranslate {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (R : d → ℤ) (v : C(UnitAddTorus d, E)) :
    Lp E 2 (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp 2 volume ℂ
    ⟨fun t => mFourier (-R) t • v t, (mFourier (-R)).continuous.smul v.continuous⟩

private lemma cellMode_ae {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (R : d → ℤ) (v : E) :
    wannierBlochCellMode R v =ᵐ[(volume : Measure (UnitAddTorus d))]
      fun t => mFourier (-R) t • v :=
  ContinuousMap.coeFn_toLp ..

private lemma inner_cellMode {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : d → ℤ) (v : E) (F : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    inner ℂ (wannierBlochCellMode R v) F =
      (mFourierBasis (d := d)).repr ((innerSL ℂ v).compLp F) (-R) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, L2.inner_def, coe_mFourierBasis]
  apply integral_congr_ae
  filter_upwards [cellMode_ae R v, coeFn_mFourierLp 2 (-R), (innerSL ℂ v).coeFn_compLp F]
    with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, inner_smul_left, RCLike.inner_apply]
  change star (mFourier (-R) t) * inner ℂ v (F t) =
    inner ℂ v (F t) * star (mFourier (-R) t)
  exact mul_comm _ _

private lemma inner_cellMode_cellMode {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R S : d → ℤ) (v w : E) :
    inner ℂ (wannierBlochCellMode R v) (wannierBlochCellMode S w) =
      (if R = S then inner ℂ v w else 0) := by
  have he : (innerSL ℂ v).compLp (wannierBlochCellMode S w) =
      inner ℂ v w • mFourierBasis (d := d) (-S) := by
    apply Lp.ext
    filter_upwards [(innerSL ℂ v).coeFn_compLp (wannierBlochCellMode S w), cellMode_ae S w,
      Lp.coeFn_smul (inner ℂ v w) (mFourierBasis (d := d) (-S)), coeFn_mFourierLp 2 (-S)]
      with t h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, coe_mFourierBasis, innerSL_apply_apply, inner_smul_right]
    change mFourier (-S) t * inner ℂ v w =
      inner ℂ v w * (mFourierLp 2 (-S)) t
    rw [h₄]
    exact mul_comm _ _
  rw [inner_cellMode, he, map_smul, HilbertBasis.repr_self]
  by_cases h : R = S
  · subst S
    simp [lp.coeFn_smul, lp.coeFn_single]
  · have h' : -R ≠ -S := fun hh => h (neg_injective hh)
    simp [lp.coeFn_smul, lp.coeFn_single, h, Pi.single_eq_of_ne h']

private lemma inner_cellMode_coeff {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : d → ℤ) (v : E) (F : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    inner ℂ (wannierBlochCellMode R v) F = inner ℂ v (mFourierCoeff F (-R)) := by
  have hIntegrable : Integrable (fun t => mFourier R t • F t) := by
    have hF : Integrable F := MemLp.integrable (by norm_num) (Lp.memLp F)
    apply hF.mono ((mFourier R).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable F))
    exact Eventually.of_forall fun t => by
      change ‖mFourier R t • F t‖ ≤ ‖F t‖
      rw [norm_smul]
      have hNorm : ‖mFourier R t‖ ≤ 1 :=
        ((mFourier R).norm_coe_le_norm t).trans_eq (mFourier_norm (n := R))
      exact mul_le_of_le_one_left (norm_nonneg _) hNorm
  rw [inner_cellMode, mFourierBasis_repr]
  simp only [mFourierCoeff, neg_neg]
  change (∫ t, mFourier R t • ((innerSL ℂ v).compLp F) t) =
    (innerSL ℂ v) (∫ t, mFourier R t • F t)
  rw [← (innerSL ℂ v).integral_comp_comm hIntegrable]
  apply integral_congr_ae
  filter_upwards [(innerSL ℂ v).coeFn_compLp F] with t ht
  rw [ht, map_smul]

/-- The Hilbert-valued inverse Bloch transform is unitary onto lattice cell
coefficients. The sign `-R` in the Fourier coefficient implements the
physical inverse factor exp(ik·R). Any Hilbert basis may be used. -/
theorem wannier_inverse_bloch_fourier {d E ι : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis ι ℂ E) :
    ∃ T : Lp E 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
        lp (fun _ : d → ℤ => E) 2,
      (∀ F R, T F R = mFourierCoeff F (-R)) ∧
      ∀ R i, T (wannierBlochCellMode R (b i)) = lp.single 2 R (b i) := by
  let v (p : (d → ℤ) × ι) := wannierBlochCellMode p.1 (b p.2)
  let w (p : (d → ℤ) × ι) : lp (fun _ : d → ℤ => E) 2 := lp.single 2 p.1 (b p.2)
  have hOrthoV : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨R,i⟩ ⟨S,j⟩
    dsimp only [v]
    rw [inner_cellMode_cellMode, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : R = S <;> simp [h, Prod.mk.injEq]
  have hOrthoW : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    rintro ⟨R,i⟩ ⟨S,j⟩
    dsimp only [w]
    rw [lp.inner_single_left]
    by_cases h : R = S
    · subst S
      simp [lp.coeFn_single, orthonormal_iff_ite.mp b.orthonormal]
    · simp [lp.coeFn_single, Pi.single_eq_of_ne h, h, Prod.mk.injEq]
  have hTotalW : (Submodule.span ℂ (range w))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro F hF
    have hZero (R : d → ℤ) (i : ι) : inner ℂ (b i) (F R) = 0 := by
      have he := (Submodule.mem_orthogonal _ _).mp hF (w (R,i)) (Submodule.subset_span ⟨_, rfl⟩)
      simpa only [w, lp.inner_single_left] using he
    apply (Submodule.mem_bot ℂ).mpr
    apply lp.ext
    funext R
    change F R = 0
    apply b.repr.injective
    apply lp.ext
    funext i
    simpa only [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply] using hZero R i
  have hTotalV : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro F hF
    have hCoeff (R : d → ℤ) : mFourierCoeff F (-R) = 0 := by
      apply b.repr.injective
      apply lp.ext
      funext i
      have he := (Submodule.mem_orthogonal _ _).mp hF (v (R,i)) (Submodule.subset_span ⟨_, rfl⟩)
      simpa only [v, inner_cellMode_coeff, b.repr_apply_apply, map_zero, lp.coeFn_zero,
        Pi.zero_apply] using he
    have hTest (u : E) : ((innerSL ℂ u).compLp F) = 0 := by
      apply (mFourierBasis (d := d)).repr.injective
      apply lp.ext
      funext R
      have he := inner_cellMode (-R) u F
      rw [inner_cellMode_coeff, hCoeff (-R), inner_zero_right, neg_neg] at he
      simpa only [map_zero, lp.coeFn_zero, Pi.zero_apply] using he.symm
    have hAE (u : E) : ∀ᵐ t ∂(volume : Measure (UnitAddTorus d)), inner ℂ u (F t) = 0 := by
      filter_upwards [(innerSL ℂ u).coeFn_compLp F,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (UnitAddTorus d)))] with t ht h0
      rw [hTest u, h0] at ht
      exact ht.symm
    obtain ⟨D, hD, hDense⟩ := (Lp.stronglyMeasurable F).isSeparable_range
    have hD₀ : ∀ᵐ t ∂(volume : Measure (UnitAddTorus d)), ∀ u ∈ D, inner ℂ u (F t) = 0 :=
      (ae_ball_iff hD).mpr fun u _ => hAE u
    apply (Submodule.mem_bot ℂ).mpr
    apply Lp.ext
    filter_upwards [hD₀,
      Lp.coeFn_zero (E := E) (p := 2) (μ := (volume : Measure (UnitAddTorus d)))] with t ht h0
    rw [h0]
    change F t = (0 : E)
    rw [← inner_self_eq_zero (𝕜 := ℂ)]
    let Z : Set E := {u | inner ℂ u (F t) = 0}
    have hSubset : D ⊆ Z := fun u hu => ht u hu
    have hClosed : IsClosed Z :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    exact closure_minimal hSubset hClosed (hDense ⟨t, rfl⟩)
  let bv := HilbertBasis.mkOfOrthogonalEqBot hOrthoV hTotalV
  let bw := HilbertBasis.mkOfOrthogonalEqBot hOrthoW hTotalW
  let T := bv.repr.trans bw.repr.symm
  have hMode (p : (d → ℤ) × ι) : T (v p) = w p := by
    change bw.repr.symm (bv.repr (v p)) = w p
    have hv : bv p = v p := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p
    have hw : bw p = w p := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p
    rw [← hv, ← hw, bv.repr_self, ← bw.repr_self, bw.repr.symm_apply_apply]
  refine ⟨T, ?_, fun R i => hMode (R,i)⟩
  intro F R
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply]
  calc
    inner ℂ (b i) (T F R) = inner ℂ (w (R,i)) (T F) :=
      (lp.inner_single_left R (b i) (T F)).symm
    _ = inner ℂ (v (R,i)) F := by
      rw [← hMode]
      exact T.inner_map_map _ _
    _ = inner ℂ (b i) (mFourierCoeff F (-R)) := inner_cellMode_coeff R (b i) F

/-- A basis-independent unitary with the same Fourier coefficient formula. -/
theorem wannier_inverse_bloch_fourier_unitary {d E : Type*} [Fintype d] [DecidableEq d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    ∃ T : Lp E 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ => E) 2,
      ∀ F R, T F R = mFourierCoeff F (-R) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
  obtain ⟨T, hT, _⟩ := wannier_inverse_bloch_fourier (d := d) b
  exact ⟨T, hT⟩

private lemma sectionTranslate_ae {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (R : d → ℤ) (v : C(UnitAddTorus d, E)) :
    wannierBlochSectionTranslate R v =ᵐ[(volume : Measure (UnitAddTorus d))]
      fun t => mFourier (-R) t • v t :=
  ContinuousMap.coeFn_toLp ..

/-- In unit-torus coordinates, the inverse character is the positive
angular phase with angular momentum `k = 2π x`. -/
theorem wannier_bloch_positive_character {d : Type*} [Fintype d]
    (R : d → ℤ) (x : d → ℝ) :
    mFourier R (fun j => (x j : UnitAddCircle)) =
      Complex.exp (∑ j, (R j : ℂ) * I * ((2 * Real.pi : ℝ) * x j : ℝ)) := by
  rw [Complex.exp_sum]
  change (∏ j, AddCircle.fourier (R j) (x j : UnitAddCircle)) = _
  apply Finset.prod_congr rfl
  intro j _
  rw [AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  ring

/-- The reciprocal character implementing translation by `A` shifts
the physical cell sequence by `R ↦ R - A`. -/
theorem wannier_inverse_bloch_fourier_translate {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (v : C(UnitAddTorus d, E)) (A R : d → ℤ) :
    mFourierCoeff (wannierBlochSectionTranslate A v) (-R) =
      mFourierCoeff (wannierBlochSectionTranslate 0 v) (-(R - A)) := by
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [sectionTranslate_ae A v, sectionTranslate_ae 0 v] with t hA h0
  rw [hA, h0, neg_neg, neg_neg, neg_zero, mFourier_zero]
  change mFourier R t • (mFourier (-A) t • v t) = mFourier (R - A) t • ((1 : ℂ) • v t)
  rw [one_smul, smul_smul, ← mFourier_add, sub_eq_add_neg]

private lemma section_translate_component {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : C(UnitAddTorus d, E)) (F : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    MemLp (fun t => inner ℂ (u t) (F t)) 2 (volume : Measure (UnitAddTorus d)) :=
  (Lp.memLp F).of_le_mul (u.continuous.aestronglyMeasurable.inner (Lp.aestronglyMeasurable F))
    (Eventually.of_forall fun t => (norm_inner_le_norm (u t) (F t)).trans
      (mul_le_mul_of_nonneg_right (u.norm_coe_le_norm t) (norm_nonneg _)))

private lemma inner_section_translate {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : d → ℤ) (u : C(UnitAddTorus d, E)) (F : Lp E 2 (volume : Measure (UnitAddTorus d))) :
    inner ℂ (wannierBlochSectionTranslate R u) F =
      (mFourierBasis (d := d)).repr
        ((section_translate_component u F).toLp (fun t => inner ℂ (u t) (F t))) (-R) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, L2.inner_def, coe_mFourierBasis]
  apply integral_congr_ae
  filter_upwards [sectionTranslate_ae R u, coeFn_mFourierLp 2 (-R),
    (section_translate_component u F).coeFn_toLp] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, inner_smul_left, RCLike.inner_apply]
  exact mul_comm _ _

/-- A continuous pointwise orthonormal finite frame has orthonormal lattice
translates. Every square-integrable section in its pointwise span lies in
the closed linear span of the translates. -/
theorem wannier_bloch_frame_translates_complete {d E ι : Type*} [Fintype d] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : ι → C(UnitAddTorus d, E))
    (hV : ∀ t, Orthonormal ℂ (fun i => v i t)) :
    let W (p : (d → ℤ) × ι) := wannierBlochSectionTranslate p.1 (v p.2)
    Orthonormal ℂ W ∧
      ∀ F : Lp E 2 (volume : Measure (UnitAddTorus d)),
        (∀ᵐ t ∂(volume : Measure (UnitAddTorus d)),
          F t ∈ Submodule.span ℂ (range (fun i => v i t))) ↔
        F ∈ (Submodule.span ℂ (range W)).topologicalClosure := by
  intro W
  constructor
  · rw [orthonormal_iff_ite]
    rintro ⟨R,i⟩ ⟨S,j⟩
    change inner ℂ (wannierBlochSectionTranslate R (v i)) (wannierBlochSectionTranslate S (v j)) = _
    rw [inner_section_translate]
    let F := wannierBlochSectionTranslate S (v j)
    have he : (section_translate_component (v i) F).toLp (fun t => inner ℂ (v i t) (F t)) =
        (if i = j then 1 else 0 : ℂ) • mFourierBasis (d := d) (-S) := by
      apply Lp.ext
      filter_upwards [(section_translate_component (v i) F).coeFn_toLp, sectionTranslate_ae S (v j),
        Lp.coeFn_smul (if i = j then 1 else 0 : ℂ) (mFourierBasis (d := d) (-S)),
        coeFn_mFourierLp 2 (-S)] with t h₁ h₂ h₃ h₄
      rw [h₁, h₃, coe_mFourierBasis]
      change inner ℂ (v i t) (F t) = (if i = j then 1 else 0 : ℂ) * (mFourierLp 2 (-S)) t
      rw [h₄]
      change F t = _ at h₂
      rw [h₂, inner_smul_right, orthonormal_iff_ite.mp (hV t)]
      exact mul_comm _ _
    rw [he, map_smul, HilbertBasis.repr_self]
    by_cases hRS : R = S
    · subst S
      by_cases hij : i = j
      · subst j
        simp [lp.single_apply]
      · simp [hij]
    · have hNeg : -R ≠ -S := fun h => hRS (neg_injective h)
      by_cases hij : i = j
      · subst j
        simp [lp.single_apply, hNeg, hRS]
      · simp [hij, hRS]
  · let B : Submodule ℂ (Lp E 2 (volume : Measure (UnitAddTorus d))) :=
      { carrier := {F | ∀ᵐ t ∂(volume : Measure (UnitAddTorus d)),
          F t ∈ Submodule.span ℂ (range (fun i => v i t))}
        zero_mem' := (Lp.coeFn_zero (E := E) (p := 2) (μ := volume)).mono fun t ht => ht.symm ▸
          (Submodule.zero_mem (Submodule.span ℂ (range (fun i => v i t))))
        add_mem' := by
          intro F G hF hG
          filter_upwards [hF, hG, Lp.coeFn_add F G] with t hFt hGt ht
          exact ht.symm ▸ Submodule.add_mem _ hFt hGt
        smul_mem' := by
          intro c F hF
          filter_upwards [hF, Lp.coeFn_smul c F] with t hFt ht
          exact ht.symm ▸ Submodule.smul_mem _ c hFt }
    have hClosed : IsClosed (B : Set (Lp E 2 (volume : Measure (UnitAddTorus d)))) := by
      apply isSeqClosed_iff_isClosed.mp
      intro F G hF hFG
      obtain ⟨n, _, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hFG).exists_seq_tendsto_ae
      have hAE : ∀ᵐ t ∂(volume : Measure (UnitAddTorus d)), ∀ k,
          F (n k) t ∈ Submodule.span ℂ (range (fun i => v i t)) :=
        ae_all_iff.mpr fun k => hF (n k)
      filter_upwards [hlim, hAE] with t hlt ht
      let M := Submodule.span ℂ (range (fun i => v i t))
      letI : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      exact (Submodule.isClosed_of_finiteDimensional M).mem_of_tendsto hlt (Eventually.of_forall ht)
    have hSpan : Submodule.span ℂ (range W) ≤ B := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨R,i⟩, rfl⟩
      exact (sectionTranslate_ae R (v i)).mono fun t ht => by
        change W (R,i) t ∈ _
        rw [show W (R,i) t = mFourier (-R) t • v i t from ht]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    intro F
    refine ⟨?_, fun h => closure_minimal hSpan hClosed h⟩
    intro hF
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    intro G hG
    have hZero (i : ι) : ∀ᵐ t ∂(volume : Measure (UnitAddTorus d)), inner ℂ (v i t) (G t) = 0 := by
      let f := (section_translate_component (v i) G).toLp (fun t => inner ℂ (v i t) (G t))
      have hf : f = 0 := by
        apply (mFourierBasis (d := d)).repr.injective
        apply lp.ext
        funext R
        have he := (Submodule.mem_orthogonal _ _).mp hG (W (-R,i)) (Submodule.subset_span ⟨_, rfl⟩)
        change inner ℂ (wannierBlochSectionTranslate (-R) (v i)) G = 0 at he
        simpa only [inner_section_translate, neg_neg, map_zero, lp.coeFn_zero, Pi.zero_apply, f] using he
      filter_upwards [(section_translate_component (v i) G).coeFn_toLp,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (UnitAddTorus d)))] with t ht h0
      change f t = _ at ht
      rw [hf, h0] at ht
      exact ht.symm
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hF, ae_all_iff.mpr hZero] with t ht hz
    have hKer : Submodule.span ℂ (range (fun i => v i t)) ≤ (innerSL ℂ (G t)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact inner_eq_zero_symm.mp (hz i)
    exact inner_eq_zero_symm.mp (hKer ht)

/-- The inverse Bloch–Floquet unitary on actual Euclidean (L²). Each
translated half-open cell is identified with its positive-phase Bochner
coefficient in the periodic-position gauge. -/
theorem wannier_physical_inverse_bloch_floquet {d : Type*} [Fintype d] [DecidableEq d] :
    ∃ T : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (volume : Measure (d → ℝ)),
      ∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R) := by
  obtain ⟨T, hT⟩ := wannier_inverse_bloch_fourier_unitary (d := d) (E := WannierReferenceCellL2 d)
  let D := wannierPhysicalCellEquiv (d := d)
  refine ⟨T.trans D.symm, fun F R => ?_⟩
  rw [← wannier_physical_cell_equiv_apply]
  change D (D.symm (T F)) R = _
  rw [D.apply_symm_apply, hT]

/-- The physical Wannier translates are orthonormal and complete in the
inverse image of the band under the actual inverse Bloch–Floquet transform.
The cell restriction formula identifies the sign and action of translations. -/
theorem wannier_physical_bloch_frame_translates {d ι : Type*}
    [Fintype d] [DecidableEq d] [Fintype ι]
    (v : ι → C(UnitAddTorus d, WannierReferenceCellL2 d))
    (hV : ∀ t, Orthonormal ℂ (fun i => v i t)) :
    ∃ T : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
        Lp ℂ 2 (volume : Measure (d → ℝ)),
      let w (p : (d → ℤ) × ι) := T (wannierBlochSectionTranslate p.1 (v p.2))
      (∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R)) ∧
      Orthonormal ℂ w ∧
      (∀ A i R, wannierPhysicalCellRestriction R (w (A,i)) =
        wannierPhysicalCellRestriction (R - A) (w (0,i))) ∧
      ∀ F : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)),
        (∀ᵐ t ∂(volume : Measure (UnitAddTorus d)),
          F t ∈ Submodule.span ℂ (range (fun i => v i t))) ↔
        T F ∈ (Submodule.span ℂ (range w)).topologicalClosure := by
  obtain ⟨T, hT⟩ := wannier_physical_inverse_bloch_floquet (d := d)
  obtain ⟨hOrtho, hComplete⟩ := wannier_bloch_frame_translates_complete v hV
  let W (p : (d → ℤ) × ι) := wannierBlochSectionTranslate p.1 (v p.2)
  refine ⟨T, hT, hOrtho.comp_linearIsometryEquiv T, ?_, ?_⟩
  · intro A i R
    change wannierPhysicalCellRestriction R (T (W (A,i))) =
      wannierPhysicalCellRestriction (R - A) (T (W (0,i)))
    rw [hT, hT]
    exact wannier_inverse_bloch_fourier_translate (v i) A R
  · intro F
    constructor
    · intro hF
      let A := T.toContinuousLinearEquiv.toContinuousLinearMap
      have he : T F ∈ (Submodule.span ℂ (range W)).topologicalClosure.map A.toLinearMap :=
        ⟨F, (hComplete F).mp hF, rfl⟩
      have h := (Submodule.topologicalClosure_map A (Submodule.span ℂ (range W))) he
      rwa [Submodule.map_span, ← Set.range_comp] at h
    · intro hF
      apply (hComplete F).mpr
      let A := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
      have he : F ∈ (Submodule.span ℂ (range (T ∘ W))).topologicalClosure.map A.toLinearMap :=
        ⟨T F, hF, T.symm_apply_apply F⟩
      have h := (Submodule.topologicalClosure_map A (Submodule.span ℂ (range (T ∘ W)))) he
      have hId : A.toLinearMap ∘ (T ∘ W) = W := funext fun p => T.symm_apply_apply (W p)
      rwa [Submodule.map_span, ← Set.range_comp, hId] at h

end Coelestis.SolidElectronic
