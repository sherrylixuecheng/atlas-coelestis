import Coelestis.SolidElectronic.WannierPhysicalBlochFourier
import Coelestis.SolidElectronic.WannierAngularBlochCoefficients
import Coelestis.SolidElectronic.WannierPlanarOrdinalLocalization
import Coelestis.SolidElectronic.WannierCompositeGapSelection
import Coelestis.SolidElectronic.WannierBlochGaugeFlux
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# BS-15 · Physical Wannier generators and Bloch frames

Absolute convergence of the Fourier series follows from exponential localization of
its cell restrictions. The orthogonality relations for all translates fix every
Fourier coefficient of the Gram matrix of the resulting continuous sections.

Reference: Brouder, Panati, Calandra, Mourougane and Marzari,
Phys. Rev. Lett. 98 (2007), 046402, Eq. (1), doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Set MeasureTheory UnitAddTorus Filter Complex
open scoped Classical ENNReal InnerProduct Topology

namespace Coelestis.SolidElectronic

-- Match the normalized Haar measure used by the multidimensional Fourier basis.
noncomputable local instance physicalParentCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance physicalParentCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance physicalParentCircleAddHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A Bloch transform with the positive physical Fourier sign. -/
noncomputable abbrev WannierPhysicalTransform (d : Type*) [Fintype d] :=
  Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ]
    Lp ℂ 2 (volume : Measure (d → ℝ))

/-- The actual spatial localization of a single Wannier function. -/
def WannierPhysicalExponentialWeight (f : Lp ℂ 2 (volume : Measure (d → ℝ))) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x)) * ‖f x‖ₑ ^ 2 ∂volume) < ∞

private lemma physical_weight_cell_norm_summable
    (f : Lp ℂ 2 (volume : Measure (d → ℝ))) (hf : WannierPhysicalExponentialWeight f) :
    Summable (fun n : d → ℤ => ‖wannierPhysicalCellRestriction n f‖) := by
  obtain ⟨b, M, hb, hM, hBound⟩ := (wannier_physical_exponential_localization_iff_cells f).mp hf
  have h := ENNReal.summable_toReal (wannier_lattice_exponential_mass_finite (d := d) b hb).ne
  have hE : Summable (fun n : d → ℤ => Real.exp (-b * wannierLatticeRadius n)) := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using h
  apply (hE.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _)
  simpa only [wannier_physical_cell_equiv_apply] using hBound

/-- A Hilbert-valued continuous mode with the forward Bloch phase. -/
noncomputable def wannierPhysicalFourierTerm (R : d → ℤ) (y : WannierReferenceCellL2 d) :
    C(UnitAddTorus d, WannierReferenceCellL2 d) :=
  ⟨fun t => mFourier (-R) t • y, (mFourier (-R)).continuous.smul continuous_const⟩

private theorem physical_bloch_section_zero (v : C(UnitAddTorus d, WannierReferenceCellL2 d)) :
    wannierBlochSectionTranslate 0 v = ContinuousMap.toLp 2 volume ℂ v := by
  unfold wannierBlochSectionTranslate
  apply congrArg (ContinuousMap.toLp 2 volume ℂ)
  ext t
  simp [mFourier_zero]

/-- An exponentially localized spatial generator has a continuous Bloch
representative. Its Fourier expansion converges in the supremum norm. -/
theorem wannier_physical_decay_continuous_bloch_section
    (T : WannierPhysicalTransform d)
    (hT : ∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R))
    (f : Lp ℂ 2 (volume : Measure (d → ℝ))) (hf : WannierPhysicalExponentialWeight f) :
    ∃ v : C(UnitAddTorus d, WannierReferenceCellL2 d),
      T (wannierBlochSectionTranslate 0 v) = f ∧
      HasSum (fun R : d → ℤ =>
        wannierPhysicalFourierTerm R (wannierPhysicalCellRestriction R f)) v := by
  let X := UnitAddTorus d
  let E := WannierReferenceCellL2 d
  let u := wannierPhysicalCellEquiv f
  let a (R : d → ℤ) : C(X, E) := wannierPhysicalFourierTerm R (u R)
  have hNorm (R : d → ℤ) : ‖a R‖ ≤ ‖u R‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
    intro t
    change ‖mFourier (-R) t • u R‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ ‖mFourier (-R)‖ * ‖u R‖ :=
        mul_le_mul_of_nonneg_right ((mFourier (-R)).norm_coe_le_norm _) (norm_nonneg _)
      _ = _ := by rw [mFourier_norm, one_mul]
  have hSummable : Summable a := by
    refine Summable.of_norm_bounded ?_ hNorm
    simpa only [u, wannier_physical_cell_equiv_apply] using physical_weight_cell_norm_summable f hf
  let v := ∑' R, a R
  refine ⟨v, ?_, ?_⟩
  · let L : C(X, E) →L[ℂ] Lp E 2 (volume : Measure X) := ContinuousMap.toLp 2 volume ℂ
    obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ E
    obtain ⟨B, hB, _⟩ := wannier_inverse_bloch_fourier (d := d) b
    have hSingle (R : d → ℤ) (y : E) : B (wannierBlochCellMode R y) = lp.single 2 R y := by
      -- Fourier unitarity gives the single-cell formula for arbitrary cell vectors.
      apply lp.ext
      funext S
      rw [hB]
      trans mFourierCoeff (wannierBlochSectionTranslate R (ContinuousMap.const X y)) (-S)
      · rfl
      rw [wannier_inverse_bloch_fourier_translate]
      have hConst : wannierBlochSectionTranslate 0 (ContinuousMap.const X y) =
          ContinuousMap.toLp 2 (volume : Measure X) ℂ (ContinuousMap.const X y) :=
        physical_bloch_section_zero _
      rw [hConst]
      unfold mFourierCoeff
      have he : (fun t => mFourier (- (-(S - R))) t •
          (ContinuousMap.toLp 2 (volume : Measure X) ℂ (ContinuousMap.const X y)) t) =ᵐ[volume]
          fun t => mFourier (S - R) t • y := by
        filter_upwards [ContinuousMap.coeFn_toLp (E := E) (p := 2) (𝕜 := ℂ)
          (volume : Measure X) (ContinuousMap.const X y)] with t ht
        change (ContinuousMap.toLp 2 (volume : Measure X) ℂ (ContinuousMap.const X y)) t = y at ht
        rw [neg_neg, ht]
      trans (∫ t : X, mFourier (S - R) t • y)
      · exact integral_congr_ae he
      rw [integral_smul_const]
      by_cases hSR : S = R
      · subst S
        simp [mFourier_zero]
      · have hNZ : S - R ≠ 0 := sub_ne_zero.mpr hSR
        have hI : (∫ t : X, mFourier (S - R) t) = 0 := by
          have hOrth := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) 0 (S - R)
          simpa [ContinuousMap.inner_toLp, mFourier_zero, RCLike.inner_apply, Ne.symm hNZ] using hOrth
        rw [hI, zero_smul]
        simp [lp.coeFn_single, Pi.single_eq_of_ne hSR]
    have hSeries := hSummable.hasSum.mapL (B.toContinuousLinearEquiv.toContinuousLinearMap.comp L)
    have hSum : HasSum (fun R => lp.single 2 R (u R)) (B (L v)) := by
      convert hSeries using 1
      · funext R
        exact (hSingle R (u R)).symm
      · rfl
    have hEq : B (L v) = u := hSum.unique (lp.hasSum_single (by norm_num) u)
    have hZero : wannierBlochSectionTranslate 0 v = L v := physical_bloch_section_zero v
    apply wannierPhysicalCellEquiv.injective
    apply lp.ext
    funext R
    rw [wannier_physical_cell_equiv_apply, hT, hZero, ← hB, hEq]
  · dsimp [v]
    simpa only [a, u, wannier_physical_cell_equiv_apply] using hSummable.hasSum


/-- Physical generators whose lattice translates are an orthonormal basis
of the Bloch band in the normalized inverse Bloch transform. -/
def WannierPhysicalBandLocalization (r : ℕ)
    (P : C(UnitAddTorus d, WannierReferenceCellL2 d →L[ℂ] WannierReferenceCellL2 d)) : Prop :=
  ∃ (T : WannierPhysicalTransform d) (w : (d → ℤ) × Fin r → Lp ℂ 2 (volume : Measure (d → ℝ))),
    (∀ F R, wannierPhysicalCellRestriction R (T F) = mFourierCoeff F (-R)) ∧
    Orthonormal ℂ w ∧
    (∀ A i R, wannierPhysicalCellRestriction R (w (A,i)) =
      wannierPhysicalCellRestriction (R - A) (w (0,i))) ∧
    (∀ F : Lp (WannierReferenceCellL2 d) 2 (volume : Measure (UnitAddTorus d)),
      (∀ᵐ t ∂(volume : Measure (UnitAddTorus d)), F t ∈ (P t).toLinearMap.range) ↔
      T F ∈ (Submodule.span ℂ (range w)).topologicalClosure) ∧
    ∀ i, WannierPhysicalExponentialWeight (w (0,i))

private lemma physical_parent_section_ae (A : d → ℤ)
    (v : C(UnitAddTorus d, WannierReferenceCellL2 d)) :
    wannierBlochSectionTranslate A v =ᵐ[(volume : Measure (UnitAddTorus d))]
      fun t => mFourier (-A) t • v t :=
  ContinuousMap.coeFn_toLp ..

/-- Orthonormality of the translates is equivalent to pointwise
orthonormality of continuous Bloch representatives. -/
theorem wannier_physical_translates_pointwise_orthonormal {r : ℕ}
    (v : Fin r → C(UnitAddTorus d, WannierReferenceCellL2 d))
    (h : Orthonormal ℂ (fun p : (d → ℤ) × Fin r => wannierBlochSectionTranslate p.1 (v p.2))) :
    ∀ t, Orthonormal ℂ (fun i => v i t) := by
  intro t
  rw [orthonormal_iff_ite]
  intro i j
  let g : C(UnitAddTorus d, ℂ) :=
    ⟨fun x => inner ℂ (v i x) (v j x), (v i).continuous.inner (v j).continuous⟩
  let c : ℂ := if i = j then 1 else 0
  let G : C(UnitAddTorus d, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
    ContinuousMap.toLp 2 volume ℂ
  have hLp : G g = c • mFourierBasis (d := d) 0 := by
    apply (mFourierBasis (d := d)).repr.injective
    apply lp.ext
    funext R
    have hCoeff : (mFourierBasis (d := d)).repr (G g) R =
        inner ℂ (wannierBlochSectionTranslate (-R) (v i)) (wannierBlochSectionTranslate 0 (v j)) := by
      rw [mFourierBasis_repr, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [physical_parent_section_ae (-R) (v i), physical_parent_section_ae 0 (v j),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (UnitAddTorus d)) g] with x h₁ h₂ h₃
      change G g x = g x at h₃
      rw [h₃, h₁, h₂, neg_neg, neg_zero, mFourier_zero]
      simp [g, mFourier_neg, inner_smul_left, smul_eq_mul]
    rw [hCoeff, (orthonormal_iff_ite.mp h) (-R,i) (0,j), map_smul, HilbertBasis.repr_self]
    by_cases hR : R = 0
    · subst R
      by_cases hij : i = j <;> simp [c, hij]
    · by_cases hij : i = j <;> simp [c, hR, hij, Pi.single_eq_of_ne hR]
  have hc : G g = G (ContinuousMap.const (UnitAddTorus d) c) := by
    rw [hLp, coe_mFourierBasis]
    change c • G (mFourier 0) = G (ContinuousMap.const (UnitAddTorus d) c)
    rw [← map_smul, mFourier_zero]
    congr 1
    ext x
    simp
  have he : g = ContinuousMap.const (UnitAddTorus d) c :=
    ContinuousMap.toLp_injective (p := 2) (μ := volume) (𝕜 := ℂ) hc
  exact congrArg (fun z : C(UnitAddTorus d, ℂ) => z t) he

/-- Exponentially localized physical generators with orthonormal and
complete translates recover a continuous pointwise Bloch frame. -/
theorem wannier_physical_band_localization_continuous_frame {r : ℕ}
    (P : C(UnitAddTorus d, WannierReferenceCellL2 d →L[ℂ] WannierReferenceCellL2 d))
    (hRank : ∀ t, Module.finrank ℂ (P t).toLinearMap.range = r)
    (hr : 0 < r) (hIdem : ∀ t, P t * P t = P t)
    (hLoc : WannierPhysicalBandLocalization r P) :
    ∃ v : Fin r → C(UnitAddTorus d, WannierReferenceCellL2 d),
      (∀ i, ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ R : d → ℤ,
        ‖mFourierCoeff (v i) (-R)‖ ≤ M * Real.exp (-b * wannierLatticeRadius R)) ∧
      ∀ t, Orthonormal ℂ (fun i => v i t) ∧
        Submodule.span ℂ (range (fun i => v i t)) = (P t).toLinearMap.range := by
  obtain ⟨T, w, hT, hOrtho, hShift, hComplete, hWeight⟩ := hLoc
  choose v hv _ using fun i => wannier_physical_decay_continuous_bloch_section T hT (w (0,i)) (hWeight i)
  have hTranslate (A : d → ℤ) (i : Fin r) : T (wannierBlochSectionTranslate A (v i)) = w (A,i) := by
    apply wannierPhysicalCellEquiv.injective
    apply lp.ext
    funext R
    simp only [wannier_physical_cell_equiv_apply]
    rw [hT, wannier_inverse_bloch_fourier_translate, ← hT, hv]
    exact (hShift A i R).symm
  have hOrth : ∀ t, Orthonormal ℂ (fun i => v i t) := by
    apply wannier_physical_translates_pointwise_orthonormal
    rw [orthonormal_iff_ite] at hOrtho ⊢
    rintro ⟨A,i⟩ ⟨B,j⟩
    rw [← T.inner_map_map, hTranslate, hTranslate, hOrtho]
  have hIn (i : Fin r) : ∀ t, v i t ∈ (P t).toLinearMap.range := by
    have he := (hComplete (wannierBlochSectionTranslate 0 (v i))).mpr (by
      rw [hv]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(0,i), rfl⟩))
    have hFix : (fun t => P t (v i t)) =ᵐ[(volume : Measure (UnitAddTorus d))] v i := by
      filter_upwards [he, physical_parent_section_ae (0 : d → ℤ) (v i)] with t ht ht₀
      rw [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul] at ht₀
      rw [ht₀] at ht
      obtain ⟨y, hy⟩ := ht
      change P t y = v i t at hy
      rw [← hy]
      exact DFunLike.congr_fun (hIdem t) y
    have hFixAll := Measure.eq_of_ae_eq hFix (P.continuous.clm_apply (v i).continuous) (v i).continuous
    intro t
    exact ⟨v i t, congrFun hFixAll t⟩
  have hDecay (i : Fin r) : ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ R : d → ℤ,
      ‖mFourierCoeff (v i) (-R)‖ ≤ M * Real.exp (-b * wannierLatticeRadius R) := by
    obtain ⟨b, M, hb, hM, hB⟩ :=
      (wannier_physical_exponential_localization_iff_cells _).mp (hWeight i)
    refine ⟨b, M, hb, hM, fun R => ?_⟩
    have hZero := physical_bloch_section_zero (v i)
    rw [← wannier_torus_fourier_toLp, ← hZero, ← hT, hv, ← wannier_physical_cell_equiv_apply]
    exact hB R
  refine ⟨v, hDecay, fun t => ⟨hOrth t, ?_⟩⟩
  letI : FiniteDimensional ℂ (P t).toLinearMap.range :=
    Module.finite_of_finrank_pos (by rw [hRank]; exact hr)
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hIn i t)
  · rw [finrank_span_eq_card (hOrth t).linearIndependent, Fintype.card_fin, hRank]

/-- A continuous orthonormal band frame whose Fourier coefficients decay
exponentially produces exponentially localized physical generators with
orthonormal and complete translates. -/
theorem wannier_physical_band_localization_of_frame {r : ℕ}
    (P : C(UnitAddTorus d, WannierReferenceCellL2 d →L[ℂ] WannierReferenceCellL2 d))
    (v : Fin r → C(UnitAddTorus d, WannierReferenceCellL2 d))
    (hFrame : ∀ t, Orthonormal ℂ (fun i => v i t) ∧
      Submodule.span ℂ (range (fun i => v i t)) = (P t).toLinearMap.range)
    (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M)
    (hDecay : ∀ i (R : d → ℤ), ‖mFourierCoeff (wannierBlochSectionTranslate 0 (v i)) (-R)‖ ≤
      M * Real.exp (-a * wannierLatticeRadius R)) :
    WannierPhysicalBandLocalization r P := by
  obtain ⟨T, hT, hOrth, hShift, hSpan⟩ :=
    wannier_physical_bloch_frame_translates v (fun t => (hFrame t).1)
  refine ⟨T, _, hT, hOrth, hShift, ?_, ?_⟩
  · intro F
    rw [← hSpan]
    apply Filter.eventually_congr
    exact Filter.Eventually.of_forall fun t => by rw [(hFrame t).2]
  · intro i
    apply (wannier_physical_exponential_localization_iff_cells _).mpr
    refine ⟨a, M, ha, hM, fun R => ?_⟩
    rw [wannier_physical_cell_equiv_apply, hT]
    exact hDecay i R


/-- The analytic forward phase in the angular momentum coordinates. -/
noncomputable def wannierPhysicalAngularSlope (n : d → ℤ) : (d → ℂ) →L[ℂ] ℂ :=
  Complex.I • (∑ j : d, (n j : ℂ) • ContinuousLinearMap.proj j)

private lemma physical_angular_slope_apply (n : d → ℤ) (z : d → ℂ) :
    wannierPhysicalAngularSlope n z = ∑ j, (n j : ℂ) * Complex.I * z j := by
  simp only [wannierPhysicalAngularSlope, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma physical_angular_slope_norm (n : d → ℤ) :
    ‖wannierPhysicalAngularSlope n‖ ≤ wannierLatticeRadius n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold wannierLatticeRadius; positivity)
  intro z
  rw [physical_angular_slope_apply]
  calc
    _ ≤ ∑ j, ‖(n j : ℂ) * Complex.I * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |(n j : ℝ)| * ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ = _ := by rw [wannierLatticeRadius, Finset.sum_mul]

private lemma physical_angular_exp_bound (n : d → ℤ) (z : d → ℂ) {b : ℝ}
    (hz : ∀ j, |(z j).im| < b) :
    ‖Complex.exp (wannierPhysicalAngularSlope n z)‖ ≤
      Real.exp (b * wannierLatticeRadius n) := by
  rw [Complex.norm_exp, physical_angular_slope_apply, Complex.re_sum, wannierLatticeRadius,
    Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro j _
  have he : ((n j : ℂ) * Complex.I * z j).re = -(n j : ℝ) * (z j).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [he]
  calc
    _ ≤ |(-(n j : ℝ)) * (z j).im| := le_abs_self _
    _ = |(n j : ℝ)| * |(z j).im| := by rw [abs_mul, abs_neg]
    _ ≤ |(n j : ℝ)| * b := mul_le_mul_of_nonneg_left (hz j).le (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- Exponentially bounded cell sequences give jointly complex differentiable
Hilbert-valued Bloch series on every smaller tube. -/
theorem wannier_physical_hilbert_fourier_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c : (d → ℤ) → E) {a b M : ℝ} (hb : b < a) (hM : 0 ≤ M)
    (hc : ∀ n, ‖c n‖ ≤ M * Real.exp (-a * wannierLatticeRadius n)) :
    DifferentiableOn ℂ (fun z => ∑' n, Complex.exp (wannierPhysicalAngularSlope n z) • c n)
      {z : d → ℂ | ∀ j, |(z j).im| < b} := by
  let tube : Set (d → ℂ) := {z | ∀ j, |(z j).im| < b}
  let ρ := (a - b) / 2
  let f (n : d → ℤ) (z : d → ℂ) := Complex.exp (wannierPhysicalAngularSlope n z) • c n
  have hρ : 0 < ρ := half_pos (sub_pos.mpr hb)
  have hSummable (s : ℝ) (hs : 0 < s) :
      Summable (fun n : d → ℤ => Real.exp (-s * wannierLatticeRadius n)) := by
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.summable_toReal (wannier_lattice_exponential_mass_finite (d := d) s hs).ne
  have hOpen : IsOpen tube := by
    convert isOpen_iInter_of_finite (fun j : d =>
      isOpen_lt (show Continuous (fun z : d → ℂ => |(z j).im|) by fun_prop)
        (continuous_const (y := b))) using 1
    ext z
    simp [tube]
  have hTerm (n : d → ℤ) (z : d → ℂ) (hz : z ∈ tube) :
      ‖f n z‖ ≤ M * Real.exp (-(a - b) * wannierLatticeRadius n) := by
    change ‖Complex.exp (wannierPhysicalAngularSlope n z) • c n‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ Real.exp (b * wannierLatticeRadius n) *
          (M * Real.exp (-a * wannierLatticeRadius n)) :=
        mul_le_mul (physical_angular_exp_bound n z hz) (hc n) (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  intro z hz
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen z hz
  have hzBall : z ∈ Metric.ball z r := Metric.mem_ball_self hr
  have hValue : Summable (fun n => f n z) :=
    ((hSummable (a - b) (sub_pos.mpr hb)).mul_left M).of_norm_bounded (fun n => hTerm n z hz)
  let df (n : d → ℤ) (w : d → ℂ) : (d → ℂ) →L[ℂ] E :=
    (Complex.exp (wannierPhysicalAngularSlope n w) • wannierPhysicalAngularSlope n).smulRight (c n)
  refine (hasFDerivAt_tsum_of_isPreconnected (f' := df) ((hSummable ρ hρ).mul_left (M / ρ))
    Metric.isOpen_ball (convex_ball z r).isPreconnected ?_ ?_ hzBall hValue hzBall).differentiableAt.differentiableWithinAt
  · intro n w _
    exact (((wannierPhysicalAngularSlope n).hasFDerivAt (x := w)).cexp).smul_const (c n)
  · intro n w hw
    let L := wannierLatticeRadius n
    have hL : 0 ≤ L := by unfold L wannierLatticeRadius; positivity
    have hExp : L ≤ Real.exp (ρ * L) / ρ := by
      apply (le_div_iff₀ hρ).2
      linarith only [Real.add_one_le_exp (ρ * L), mul_comm ρ L]
    dsimp only [df]
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, mul_right_comm, ← norm_smul]
    change ‖f n w‖ * ‖wannierPhysicalAngularSlope n‖ ≤ _
    calc
      _ ≤ (M * Real.exp (-(a - b) * L)) * L :=
        mul_le_mul (hTerm n w (hBall hw)) (physical_angular_slope_norm n) (norm_nonneg _) (by positivity)
      _ ≤ (M * Real.exp (-(a - b) * L)) * (Real.exp (ρ * L) / ρ) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by
        calc
          _ = (M / ρ) * (Real.exp (-(a - b) * L) * Real.exp (ρ * L)) := by ring
          _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [ρ]; ring


private lemma physical_angular_character_periodic (n : d → ℤ) (z : d → ℂ) (j : d) :
    Complex.exp (wannierPhysicalAngularSlope n (Function.update z j (z j + 2 * Real.pi))) =
      Complex.exp (wannierPhysicalAngularSlope n z) := by
  have hu : Function.update z j (z j + 2 * Real.pi) = z + Pi.single j (2 * Real.pi : ℂ) := by
    funext i
    by_cases hj : i = j
    · subst i
      simp
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  have hs : wannierPhysicalAngularSlope n (Pi.single j (2 * Real.pi : ℂ)) =
      (n j : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [physical_angular_slope_apply, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
      ring
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  rw [hu, map_add, Complex.exp_add, hs, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A continuous torus Bloch section with exponentially decaying coefficients
has a periodic jointly holomorphic angular extension. -/
theorem wannier_torus_exponential_coefficients_holomorphic
    (v : C(UnitAddTorus d, WannierReferenceCellL2 d)) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hDecay : ∀ R : d → ℤ, ‖mFourierCoeff v (-R)‖ ≤ M * Real.exp (-a * wannierLatticeRadius R)) :
    ∃ U : (d → ℂ) → WannierReferenceCellL2 d,
      DifferentiableOn ℂ U {z | ∀ j, |(z j).im| < a / 2} ∧
      (∀ z j, U (Function.update z j (z j + 2 * Real.pi)) = U z) ∧
      ∀ x : d → ℝ, U (fun j => (x j : ℂ)) =
        v (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  obtain ⟨T, hT⟩ := wannier_physical_inverse_bloch_floquet (d := d)
  let f := T (wannierBlochSectionTranslate 0 v)
  have hz := physical_bloch_section_zero v
  have hCoef (R : d → ℤ) : wannierPhysicalCellRestriction R f = mFourierCoeff v (-R) := by
    change wannierPhysicalCellRestriction R (T (wannierBlochSectionTranslate 0 v)) = _
    rw [hT, hz, wannier_torus_fourier_toLp]
  have hf : WannierPhysicalExponentialWeight f := by
    apply (wannier_physical_exponential_localization_iff_cells f).mpr
    refine ⟨a, M, ha, hM, fun R => ?_⟩
    simpa only [wannier_physical_cell_equiv_apply, hCoef] using hDecay R
  obtain ⟨v', hv', hSeries⟩ := wannier_physical_decay_continuous_bloch_section T hT f hf
  have he : v' = v := by
    have he' := T.injective hv'
    apply ContinuousMap.toLp_injective (p := 2) (μ := volume) (𝕜 := ℂ)
    simpa only [physical_bloch_section_zero] using he'
  rw [he] at hSeries
  let U (z : d → ℂ) := ∑' R : d → ℤ,
    Complex.exp (wannierPhysicalAngularSlope R z) • mFourierCoeff v R
  have hAbs (R : d → ℤ) : wannierLatticeRadius (-R) = wannierLatticeRadius R := by
    simp [wannierLatticeRadius, Pi.neg_apply]
  refine ⟨U, wannier_physical_hilbert_fourier_differentiable (a := a) (b := a / 2) _ (by linarith) hM ?_, ?_, ?_⟩
  · intro R
    simpa only [neg_neg, hAbs] using hDecay (-R)
  · intro z j
    simp only [U, physical_angular_character_periodic]
  · intro x
    let t : UnitAddTorus d := fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)
    have ht := hSeries.mapL (ContinuousMap.evalCLM ℂ t)
    change U (fun j => (x j : ℂ)) = ContinuousMap.evalCLM ℂ t v
    rw [← ht.tsum_eq]
    change (∑' R : d → ℤ, Complex.exp (wannierPhysicalAngularSlope R (fun j => (x j : ℂ))) •
      mFourierCoeff v R) = _
    rw [← (Equiv.neg (d → ℤ)).tsum_eq]
    apply tsum_congr
    intro R
    change Complex.exp (wannierPhysicalAngularSlope (-R) (fun j => (x j : ℂ))) • mFourierCoeff v (-R) =
      mFourier (-R) t • wannierPhysicalCellRestriction R f
    rw [hCoef, wannier_bloch_positive_character, physical_angular_slope_apply]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hπ : 2 * Real.pi ≠ 0 := by positivity
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hπ]


private lemma angular_pi_update_real {d : Type*} [DecidableEq d] (x : d → ℝ) (j : d) :
    (fun i => ((x + (Pi.single j (2 * Real.pi : ℝ) : d → ℝ)) i : ℂ)) =
      Function.update (fun i => (x i : ℂ)) j ((x j : ℂ) + 2 * Real.pi) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [Complex.ofReal_add, Complex.ofReal_mul]
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

/-- Three-dimensional analytic localization is equivalent to genuine
Euclidean exponential localization of orthonormal band generators. The
projection in angular coordinates and on the torus are identified by the
normalization (k = 2πt). -/
theorem wannier_physical_three_dimensional_localization_iff {r : ℕ} (hr : 0 < r)
    (P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3)))
    (Q : (Fin 3 → ℂ) → WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3))
    (s : Set (Fin 3 → ℂ)) (hs : IsOpen s) (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hP : ∀ x : Fin 3 → ℝ, Q (fun j => (x j : ℂ)) =
      P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)))
    (hRank : ∀ t, Module.finrank ℂ (P t).toLinearMap.range = r)
    (hIdem : ∀ t, P t * P t = P t) :
    WannierHilbertThreeDimensionalLocalization r Q s ↔ WannierPhysicalBandLocalization r P := by
  constructor
  · rintro ⟨V, u, a, M, hu, huSub, huReal, huHol, huPer, huFrame, ha, hM, hDecay⟩
    let g (i : Fin r) (x : Fin 3 → ℝ) := V i (fun j => (x j : ℂ))
    have hg (i : Fin r) : Continuous (g i) :=
      (huHol i).continuousOn.comp_continuous (continuous_pi fun j =>
        Complex.continuous_ofReal.comp (continuous_apply j)) huReal
    have hp (i : Fin r) (j : Fin 3) : Function.Periodic (g i) (Pi.single j (2 * Real.pi)) := by
      intro x
      dsimp only [g]
      rw [angular_pi_update_real x j, huPer]
    choose v hv using fun i => wannier_angular_continuous_torus_descend (g i) (hg i) (hp i)
    refine wannier_physical_band_localization_of_frame P v ?_ a M ha hM ?_
    · intro t
      obtain ⟨y, hy⟩ := (show Function.Surjective (fun y : Fin 3 → ℝ => fun j =>
        (y j : UnitAddCircle)) from Function.Surjective.piMap fun _ =>
          QuotientAddGroup.mk_surjective) t
      let x : Fin 3 → ℝ := fun j => (2 * Real.pi) * y j
      have hx : (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) = t := by
        convert hy using 1
        funext j
        dsimp [x]
        rw [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      have he (i : Fin r) : v i t = V i (fun j => (x j : ℂ)) := by rw [← hx, hv]
      simpa only [he, hP, hx] using huFrame x
    · intro i R
      have hR : ![R 0, R 1, R 2] = R := by funext k; fin_cases k <;> rfl
      have hCoeff := wannier_angular_three_coeff_eq_torus (fun x y z => V i ![x,y,z])
        (v i) (R 0) (R 1) (R 2) (fun x y z => by
          have he : (fun j : Fin 3 => ((![(x : ℝ),y,z] j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
              ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle),
                ((z / (2 * Real.pi) : ℝ) : UnitAddCircle)] := by
            funext j
            fin_cases j <;> rfl
          have he' : (fun j => (((![x,y,z] : Fin 3 → ℝ) j : ℝ) : ℂ)) = ![(x : ℂ),(y : ℂ),(z : ℂ)] := by
            funext j
            fin_cases j <;> rfl
          simpa only [g, he, he'] using (hv i ![x,y,z]).symm)
      rw [hR] at hCoeff
      rw [physical_bloch_section_zero, wannier_torus_fourier_toLp, ← hCoeff]
      simpa [wannierLatticeRadius, Fin.sum_univ_three, add_assoc] using hDecay i (R 0) (R 1) (R 2)
  · intro h
    obtain ⟨v, hDecay, hFrame⟩ := wannier_physical_band_localization_continuous_frame P hRank hr hIdem h
    choose a M ha hM hB using hDecay
    choose V hVdiff hVper hVreal using fun i =>
      wannier_torus_exponential_coefficients_holomorphic (v i) (ha i) (hM i) (hB i)
    let tube (i : Fin r) : Set (Fin 3 → ℂ) := {z | ∀ j, |(z j).im| < a i / 2}
    let u := s ∩ ⋂ i, tube i
    have hu : IsOpen u := hs.inter (isOpen_iInter_of_finite fun i => by
      convert isOpen_iInter_of_finite (fun j : Fin 3 =>
        isOpen_lt (show Continuous (fun z : Fin 3 → ℂ => |(z j).im|) by fun_prop)
          (continuous_const (y := a i / 2))) using 1
      ext z
      simp [tube])
    have huReal (x : Fin 3 → ℝ) : (fun j => (x j : ℂ)) ∈ u := by
      refine ⟨hReal x, mem_iInter.mpr fun i => ?_⟩
      intro j
      simpa only [Complex.ofReal_im, abs_zero] using half_pos (ha i)
    have hHol (i : Fin r) : DifferentiableOn ℂ (V i) u :=
      (hVdiff i).mono (fun _ hz => mem_iInter.mp hz.2 i)
    let pack (z : ℂ × (ℂ × ℂ)) : Fin 3 → ℂ := ![z.1,z.2.1,z.2.2]
    have hPack : Differentiable ℂ pack := by
      apply differentiable_pi.mpr
      intro j
      fin_cases j
      · change Differentiable ℂ (fun z : ℂ × (ℂ × ℂ) => z.1)
        exact differentiable_fst
      · change Differentiable ℂ (fun z : ℂ × (ℂ × ℂ) => z.2.1)
        exact differentiable_fst.comp differentiable_snd
      · change Differentiable ℂ (fun z : ℂ × (ℂ × ℂ) => z.2.2)
        exact differentiable_snd.comp differentiable_snd
    have hWrap (i : Fin r) : DifferentiableOn ℂ (V i ∘ pack) (pack ⁻¹' u) :=
      (hHol i).comp hPack.differentiableOn (fun _ h => h)
    have hX (i : Fin r) (y z : ℂ) : Function.Periodic (fun x => V i (pack (x,y,z)))
        (2 * Real.pi : ℂ) := by
      intro x
      convert hVper i ![x,y,z] 0 using 2
      funext k
      fin_cases k <;> simp [pack, Function.update]
    have hY (i : Fin r) (x z : ℂ) : Function.Periodic (fun y => V i (pack (x,y,z)))
        (2 * Real.pi : ℂ) := by
      intro y
      convert hVper i ![x,y,z] 1 using 2
      funext k
      fin_cases k <;> simp [pack, Function.update]
    have hZ (i : Fin r) (x y : ℂ) : Function.Periodic (fun z => V i (pack (x,y,z)))
        (2 * Real.pi : ℂ) := by
      intro z
      convert hVper i ![x,y,z] 2 using 2
      funext k
      fin_cases k <;> simp [pack, Function.update]
    obtain ⟨a', M', ha', hM', hDecay'⟩ := wannier_hilbert_three_dimensional_frame_decay
      (fun i => V i ∘ pack) (pack ⁻¹' u) (hu.preimage hPack.continuous)
      (fun x y z => by
        have he : (fun j => (((![x,y,z] : Fin 3 → ℝ) j : ℝ) : ℂ)) = ![(x : ℂ),(y : ℂ),(z : ℂ)] := by
          funext j
          fin_cases j <;> rfl
        simpa only [Set.mem_preimage, pack, he] using huReal ![x,y,z])
      hX hY hZ hWrap
    refine ⟨V, u, a', M', hu, inter_subset_left, huReal, hHol, hVper, ?_, ha', hM', ?_⟩
    · intro x
      simpa only [hVreal, hP] using hFrame (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle))
    · simpa [pack, Function.comp_def] using hDecay'


/-- In dimension two, the angular analytic localization criterion is
equivalent to Euclidean exponential localization of the band generators. -/
theorem wannier_physical_two_dimensional_localization_iff {r : ℕ} (hr : 0 < r)
    (P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2)))
    (Q : ℂ × ℂ → WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2))
    (s : Set (ℂ × ℂ)) (hs : IsOpen s) (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s)
    (hP : ∀ x y : ℝ, Q (x, y) =
      P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)])
    (hRank : ∀ t, Module.finrank ℂ (P t).toLinearMap.range = r)
    (hIdem : ∀ t, P t * P t = P t) :
    WannierHilbertTwoDimensionalLocalization r Q s ↔ WannierPhysicalBandLocalization r P := by
  let q (x : Fin 2 → ℝ) : UnitAddTorus (Fin 2) := fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)
  have hq (x y : ℝ) : q ![x,y] =
      ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] := by
    funext j
    fin_cases j <;> rfl
  have hSurj : Function.Surjective q := by
    intro t
    have hs₀ : Function.Surjective (fun x : ℝ => (x : UnitAddCircle)) := QuotientAddGroup.mk_surjective
    choose y hy using fun j => hs₀ (t j)
    refine ⟨fun j => (2 * Real.pi) * y j, ?_⟩
    funext j
    dsimp [q]
    change (((2 * Real.pi) * y j / (2 * Real.pi) : ℝ) : UnitAddCircle) = t j
    rw [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    exact hy j
  constructor
  · rintro ⟨V, u, a, M, hu, huSub, huReal, huHol, hX, hY, huFrame, ha, hM, hDecay⟩
    let g (i : Fin r) (x : Fin 2 → ℝ) := V i (x 0, x 1)
    have hg (i : Fin r) : Continuous (g i) :=
      (huHol i).continuousOn.comp_continuous (by fun_prop) (fun x => huReal (x 0) (x 1))
    have hp (i : Fin r) (j : Fin 2) : Function.Periodic (g i) (Pi.single j (2 * Real.pi)) := by
      intro x
      fin_cases j
      · simpa [g, Pi.add_apply, Pi.single_eq_of_ne, Complex.ofReal_add, Complex.ofReal_mul] using
          hX i (x 1) (x 0)
      · simpa [g, Pi.add_apply, Pi.single_eq_of_ne, Complex.ofReal_add, Complex.ofReal_mul] using
          hY i (x 0) (x 1)
    choose v hv using fun i => wannier_angular_continuous_torus_descend (g i) (hg i) (hp i)
    refine wannier_physical_band_localization_of_frame P v ?_ a M ha hM ?_
    · intro t
      obtain ⟨x, rfl⟩ := hSurj t
      have hx : ![x 0,x 1] = x := by funext j; fin_cases j <;> rfl
      have he (i : Fin r) : v i (q x) = V i (x 0,x 1) := hv i x
      simpa only [he, hP, ← hq, hx] using huFrame (x 0) (x 1)
    · intro i R
      have hR : ![R 0, R 1] = R := by funext j; fin_cases j <;> rfl
      have hCoeff := wannier_angular_two_coeff_eq_torus (fun x y => V i (x,y)) (v i)
        (R 0) (R 1) (fun x y => by simpa [g, ← hq] using (hv i ![x,y]).symm)
      rw [hR] at hCoeff
      rw [physical_bloch_section_zero, wannier_torus_fourier_toLp, ← hCoeff]
      simpa [wannierLatticeRadius, Fin.sum_univ_two] using hDecay i (R 0) (R 1)
  · intro h
    obtain ⟨v, hDecay, hFrame⟩ := wannier_physical_band_localization_continuous_frame P hRank hr hIdem h
    choose a M ha hM hB using hDecay
    choose U hUdiff hUper hUreal using fun i =>
      wannier_torus_exponential_coefficients_holomorphic (v i) (ha i) (hM i) (hB i)
    let V (i : Fin r) (z : ℂ × ℂ) := U i ![z.1,z.2]
    let tube (i : Fin r) : Set (ℂ × ℂ) := {z | |z.1.im| < a i / 2 ∧ |z.2.im| < a i / 2}
    let u := s ∩ ⋂ i, tube i
    have hu : IsOpen u := hs.inter (isOpen_iInter_of_finite fun i =>
      (isOpen_lt (show Continuous (fun z : ℂ × ℂ => |z.1.im|) by fun_prop)
        (continuous_const (y := a i / 2))).inter
      (isOpen_lt (show Continuous (fun z : ℂ × ℂ => |z.2.im|) by fun_prop)
        (continuous_const (y := a i / 2))))
    have huReal (x y : ℝ) : ((x : ℂ), (y : ℂ)) ∈ u := by
      refine ⟨hReal x y, mem_iInter.mpr fun i => ?_⟩
      simpa [tube] using half_pos (ha i)
    have hHol (i : Fin r) : DifferentiableOn ℂ (V i) u := by
      have hPack : Differentiable ℂ (fun z : ℂ × ℂ => ![z.1,z.2]) := by
        apply differentiable_pi.mpr
        intro j
        fin_cases j
        · exact differentiable_fst
        · exact differentiable_snd
      apply (hUdiff i).comp hPack.differentiableOn
      intro z hz j
      have hj := mem_iInter.mp hz.2 i
      fin_cases j
      · exact hj.1
      · exact hj.2
    have hX (i : Fin r) (y : ℂ) : Function.Periodic (fun x => V i (x,y)) (2 * Real.pi : ℂ) := by
      intro x
      convert hUper i ![x,y] 0 using 2
      funext j
      fin_cases j <;> simp [Function.update, V]
    have hY (i : Fin r) (x : ℂ) : Function.Periodic (fun y => V i (x,y)) (2 * Real.pi : ℂ) := by
      intro y
      convert hUper i ![x,y] 1 using 2
      funext j
      fin_cases j <;> simp [Function.update, V]
    have hSection (i : Fin r) (x y : ℝ) : V i (x,y) = v i (q ![x,y]) := by
      have he : (fun j => (((![x,y] : Fin 2 → ℝ) j : ℝ) : ℂ)) = ![(x : ℂ),(y : ℂ)] := by
        funext j
        fin_cases j <;> rfl
      simpa only [V, q, he] using hUreal i ![x,y]
    have hNE : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩, Finset.mem_univ _⟩
    let a' := Finset.univ.inf' hNE a
    let M' := ∑ i, M i
    have ha' : 0 < a' := (Finset.lt_inf'_iff hNE).mpr fun i _ => ha i
    have hM' : 0 ≤ M' := Finset.sum_nonneg fun i _ => hM i
    refine ⟨V, u, a', M', hu, inter_subset_left, huReal, hHol, hX, hY, ?_, ha', hM', ?_⟩
    · intro x y
      simpa only [hSection, hP, ← hq] using hFrame (q ![x,y])
    · intro i m n
      rw [wannier_angular_two_coeff_eq_torus _ (v i) m n (fun x y => by rw [hSection, hq])]
      have hBound := hB i ![m,n]
      have hRate : a' ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
      have hConst : M i ≤ M' := Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ i)
      exact (by simpa [wannierLatticeRadius, Fin.sum_univ_two] using hBound :
        ‖mFourierCoeff (v i) (-![m,n])‖ ≤ M i * Real.exp (-a i * (|(m : ℝ)| + |(n : ℝ)|))).trans
        (mul_le_mul hConst (Real.exp_le_exp.mpr (by
          have hn : 0 ≤ |(m : ℝ)| + |(n : ℝ)| := by positivity
          linarith only [mul_le_mul_of_nonneg_right hRate hn])) (Real.exp_pos _).le hM')


private theorem physical_cell_pullback_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (f : X → Y) (g : Y → X)
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ) (hfg : ∀ x, g (f x) = x) :
    ∃ e : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      (∀ u : Lp ℂ 2 ν, e u =ᵐ[μ] fun x => u (f x)) ∧
      ∀ u : Lp ℂ 2 μ, e.symm u =ᵐ[ν] fun y => u (g y) := by
  let A : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ f hf
  have hPullback (u : Lp ℂ 2 μ) : A (Lp.compMeasurePreserving g hg u) = u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving g hg u) hf,
      hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hg)] with x hx hy
    change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving g hg u) x =
      Lp.compMeasurePreserving g hg u (f x) at hx
    change Lp.compMeasurePreserving g hg u (f x) = u (g (f x)) at hy
    exact hx.trans (hy.trans (congrArg (fun t => u t) (hfg x)))
  let e := LinearIsometryEquiv.ofSurjective A (fun u => ⟨_, hPullback u⟩)
  refine ⟨e, fun u => Lp.coeFn_compMeasurePreserving u hf, fun u => ?_⟩
  have hEq : e (Lp.compMeasurePreserving g hg u) = u := hPullback u
  have hBack : e.symm u = Lp.compMeasurePreserving g hg u := by
    calc
      _ = e.symm (e (Lp.compMeasurePreserving g hg u)) := congrArg e.symm hEq.symm
      _ = _ := e.symm_apply_apply _
  rw [hBack]
  exact Lp.coeFn_compMeasurePreserving u hg

/-- The geometric half-open reference cell has the same normalized (L²)
realization as the position torus. The equivalence is evaluation on the
canonical representatives almost everywhere. -/
theorem wannier_reference_cell_position_torus :
    ∃ e : WannierReferenceCellL2 d ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus d)),
      (∀ u : WannierReferenceCellL2 d, e u =ᵐ[volume]
        fun t => u (UnitAddTorus.measurableEquivPiIoc (0 : d → ℝ) t).val) ∧
      ∀ u : Lp ℂ 2 (volume : Measure (UnitAddTorus d)),
        e.symm u =ᵐ[(volume : Measure (d → ℝ)).restrict (wannierPhysicalCell 0)]
          fun x => u (fun j => (x j : UnitAddCircle)) := by
  let I : Set (d → ℝ) := {x | ∀ i, x i ∈ Ioc ((0 : d → ℝ) i) (((0 : d → ℝ) i) + 1)}
  let μ := (volume : Measure (d → ℝ)).restrict (wannierPhysicalCell 0)
  let f (t : UnitAddTorus d) : d → ℝ := (UnitAddTorus.measurableEquivPiIoc (0 : d → ℝ) t).val
  let g (x : d → ℝ) : UnitAddTorus d := fun j => x j
  have hI₀ : I = Set.pi univ (fun _ => Ioc (0 : ℝ) 1) := by
    ext x
    simp [I, Set.mem_pi]
  have hI : MeasurableSet I := hI₀.symm ▸ MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  have hμ : μ = (volume : Measure (d → ℝ)).restrict I := by
    change ((Measure.pi fun _ : d => (volume : Measure ℝ))).restrict (wannierPhysicalCell 0) =
      ((Measure.pi fun _ : d => (volume : Measure ℝ))).restrict I
    simp only [wannierPhysicalCell, Pi.zero_apply, Int.cast_zero, zero_add, hI₀, Measure.restrict_pi_pi,
      restrict_Ico_eq_restrict_Ioc]
  have hf : MeasurePreserving f (volume : Measure (UnitAddTorus d)) μ := by
    rw [hμ]
    have hSub : MeasurePreserving (Subtype.val : I → d → ℝ)
        ((volume : Measure (d → ℝ)).comap Subtype.val) ((volume : Measure (d → ℝ)).restrict I) :=
      ⟨measurable_subtypeVal, map_comap_subtypeVal hI _⟩
    exact hSub.comp (UnitAddTorus.measurePreserving_equivPiIoc (0 : d → ℝ))
  have hfg (t : UnitAddTorus d) : g (f t) = t :=
    (UnitAddTorus.measurableEquivPiIoc (0 : d → ℝ)).symm_apply_apply t
  have hg : MeasurePreserving g μ (volume : Measure (UnitAddTorus d)) := by
    have hm : Measurable g := Measurable.of_eval (fun j : d =>
      AddCircle.measurable_mk'.comp (measurable_pi_apply j))
    have he : g ∘ f = id := funext hfg
    refine ⟨hm, ?_⟩
    rw [← hf.map_eq, Measure.map_map hm hf.measurable, he, Measure.map_id]
  exact physical_cell_pullback_equiv f g hf hg hfg

/-- The planar Hamiltonian Fourier coordinates and the geometric reference
cell are identified by the actual position-torus Fourier equivalence. -/
theorem wannier_planar_fourier_reference_cell :
    ∃ e : WannierPlanarFourierCoefficients ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2),
      ∀ u, e (wannierPlanarFourierTransform u) =ᵐ[(volume : Measure (Fin 2 → ℝ)).restrict
        (wannierPhysicalCell 0)] fun x => u (fun j => (x j : UnitAddCircle)) := by
  obtain ⟨T, _, hT⟩ := wannier_reference_cell_position_torus (d := Fin 2)
  refine ⟨wannierPlanarFourierTransform.symm.trans T.symm, fun u => ?_⟩
  change T.symm (wannierPlanarFourierTransform.symm (wannierPlanarFourierTransform u)) =ᵐ[_] _
  rw [wannierPlanarFourierTransform.symm_apply_apply]
  exact hT u

/-- The closed-cube Schrödinger cell measure and the half-open physical cell
have the same (L²) realization, through the position torus. -/
theorem wannier_three_cube_reference_cell :
    ∃ e : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3),
      ∃ A : Lp ℂ 2 wannierFourierCellMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))),
        (∀ u, A u =ᵐ[volume] fun t => u (wannierFourierCubeRepresentative t)) ∧
        (∀ u, e u =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (wannierPhysicalCell 0)]
          fun x => A u (fun j => (x j : UnitAddCircle))) := by
  let f := wannierFourierCubeRepresentative
  let g (x : Fin 3 → unitInterval) : UnitAddTorus (Fin 3) := fun j => (x j : ℝ)
  have hf : MeasurePreserving f volume wannierFourierCellMeasure := by
    refine ⟨Measurable.of_eval (fun j : Fin 3 => ?_), rfl⟩
    apply Measurable.subtype_mk
    exact (measurable_pi_apply j).comp (measurable_subtypeVal.comp
      (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)).measurable)
  have hComp (t : UnitAddTorus (Fin 3)) : g (f t) = t :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin 3 → ℝ)).symm_apply_apply t
  have hg : MeasurePreserving g wannierFourierCellMeasure volume := by
    have hm : Measurable g := Measurable.of_eval fun j : Fin 3 =>
      AddCircle.measurable_mk'.comp (measurable_subtypeVal.comp (measurable_pi_apply j))
    refine ⟨hm, ?_⟩
    rw [← hf.map_eq, Measure.map_map hm hf.measurable, show g ∘ f = id from funext hComp, Measure.map_id]
  obtain ⟨A, hA, _⟩ := physical_cell_pullback_equiv f g hf hg hComp
  obtain ⟨T, _, hT⟩ := wannier_reference_cell_position_torus (d := Fin 3)
  exact ⟨A.trans T.symm, A, hA, fun u => hT (A u)⟩


section CellUnitary

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private noncomputable abbrev physicalCellConj (e : E ≃ₗᵢ[ℂ] F) := e.toContinuousLinearEquiv.conjContinuousAlgEquiv

private lemma physical_cell_conj_range (e : E ≃ₗᵢ[ℂ] F) (P : E →L[ℂ] E) :
    (physicalCellConj e P).toLinearMap.range = P.toLinearMap.range.map e.toLinearEquiv.toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨P (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, by change e (P (e.symm (e x))) = e (P x); rw [e.symm_apply_apply]⟩

private lemma physical_cell_strip_coeff_map (e : E ≃ₗᵢ[ℂ] F) (u : ℂ → E) (m : ℤ) :
    wannierHilbertStripCoeff (e ∘ u) m = e (wannierHilbertStripCoeff u m) := by
  unfold wannierHilbertStripCoeff
  rw [map_smul]
  congr 1
  change _ = e.toLinearIsometry (∫ x in (0 : ℝ)..2 * Real.pi,
    Complex.exp ((m : ℂ) * Complex.I * x) • u x)
  rw [← e.toLinearIsometry.intervalIntegral_comp_comm]
  apply intervalIntegral.integral_congr
  intro x hx
  simp [Function.comp_def]

private theorem physical_cell_three_localization_map (e : E ≃ₗᵢ[ℂ] F) {r : ℕ}
    (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
    (h : WannierHilbertThreeDimensionalLocalization r Q s) :
    WannierHilbertThreeDimensionalLocalization r (fun z => physicalCellConj e (Q z)) s := by
  obtain ⟨V, u, a, M, hu, huSub, huReal, hHol, hPer, hF, ha, hM, hDecay⟩ := h
  refine ⟨fun i => e ∘ V i, u, a, M, hu, huSub, huReal, ?_, ?_, ?_, ha, hM, ?_⟩
  · intro i
    exact e.toContinuousLinearEquiv.differentiable.comp_differentiableOn (hHol i)
  · intro i z k
    simp [Function.comp_def, hPer]
  · intro x
    obtain ⟨ho, hSpan⟩ := hF x
    refine ⟨ho.comp_linearIsometryEquiv e, ?_⟩
    rw [physical_cell_conj_range, ← hSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  · intro i m n l
    unfold wannierHilbertThreeDimensionalCoeff
    simp_rw [show ∀ z y, (fun x => (e ∘ V i) ![x,y,z]) = e ∘ fun x => V i ![x,y,z] from
      fun _ _ => rfl, physical_cell_strip_coeff_map]
    simp_rw [show ∀ z, (fun y => e (wannierHilbertStripCoeff (fun x => V i ![x,y,z]) m)) =
      e ∘ (fun y => wannierHilbertStripCoeff (fun x => V i ![x,y,z]) m) from fun _ => rfl,
      physical_cell_strip_coeff_map]
    rw [show (fun z => e (wannierHilbertStripCoeff (fun y =>
        wannierHilbertStripCoeff (fun x => V i ![x,y,z]) m) n)) = e ∘ (fun z =>
          wannierHilbertStripCoeff (fun y => wannierHilbertStripCoeff (fun x => V i ![x,y,z]) m) n) from rfl,
      physical_cell_strip_coeff_map, e.norm_map]
    exact hDecay i m n l

private theorem physical_cell_two_localization_map (e : E ≃ₗᵢ[ℂ] F) {r : ℕ}
    (Q : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ))
    (h : WannierHilbertTwoDimensionalLocalization r Q s) :
    WannierHilbertTwoDimensionalLocalization r (fun z => physicalCellConj e (Q z)) s := by
  obtain ⟨V, u, a, M, hu, huSub, huReal, hHol, hX, hY, hF, ha, hM, hDecay⟩ := h
  refine ⟨fun i => e ∘ V i, u, a, M, hu, huSub, huReal, ?_, ?_, ?_, ?_, ha, hM, ?_⟩
  · intro i
    exact e.toContinuousLinearEquiv.differentiable.comp_differentiableOn (hHol i)
  · intro i y x
    exact congrArg e (hX i y x)
  · intro i x y
    exact congrArg e (hY i x y)
  · intro x y
    obtain ⟨ho, hSpan⟩ := hF x y
    refine ⟨ho.comp_linearIsometryEquiv e, ?_⟩
    rw [physical_cell_conj_range, ← hSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  · intro i m n
    unfold wannierHilbertTwoDimensionalCoeff
    simp_rw [show ∀ y, (fun x => (e ∘ V i) (x,y)) = e ∘ (fun x => V i (x,y)) from fun _ => rfl,
      physical_cell_strip_coeff_map]
    rw [show (fun y => e (wannierHilbertStripCoeff (fun x => V i (x,y)) m)) =
      e ∘ (fun y => wannierHilbertStripCoeff (fun x => V i (x,y)) m) from rfl,
      physical_cell_strip_coeff_map, e.norm_map]
    exact hDecay i m n

private lemma physical_cell_conj_symm (e : E ≃ₗᵢ[ℂ] F) (P : E →L[ℂ] E) :
    physicalCellConj e.symm (physicalCellConj e P) = P := by
  ext x
  change e.symm (e (P (e.symm (e x)))) = P x
  rw [e.symm_apply_apply, e.symm_apply_apply]

end CellUnitary


private lemma physical_torus_normalized_surjective : Function.Surjective
    (fun x : d → ℝ => fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) := by
  intro t
  have hs : Function.Surjective (fun x : ℝ => (x : UnitAddCircle)) := QuotientAddGroup.mk_surjective
  choose y hy using fun j => hs (t j)
  refine ⟨fun j => (2 * Real.pi) * y j, ?_⟩
  funext j
  change (((2 * Real.pi) * y j / (2 * Real.pi) : ℝ) : UnitAddCircle) = t j
  rw [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  exact hy j

/-- The three occupied-band trace fluxes classify real-space exponential
localization after the physical cell unitary. -/
theorem wannier_three_dimensional_intrinsic_physical_localization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3))
    (Q : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ)) (hs : IsOpen s)
    (hReal : ∀ x : Fin 3 → ℝ, (fun j => (x j : ℂ)) ∈ s)
    (hHol : AnalyticOnNhd ℂ Q s)
    (hPer : ∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z)
    (hFiber : ∀ x : Fin 3 → ℝ, let z := fun j => (x j : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ Module.finrank ℂ (Q z).toLinearMap.range = r + 1) :
    ∃ P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3)),
      (∀ x : Fin 3 → ℝ, P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (fun j => (x j : ℂ)))) ∧
      (WannierHilbertThreeFaceFluxZero (fun p => Q (wannierGappedMomentum p)) ↔
        WannierPhysicalBandLocalization (r + 1) P) := by
  let Q' (z : Fin 3 → ℂ) := physicalCellConj e (Q z)
  let g (x : Fin 3 → ℝ) := Q' (fun j => (x j : ℂ))
  have hg : Continuous g := (physicalCellConj e).continuous.comp
    (hHol.continuousOn.comp_continuous (continuous_pi fun j =>
      Complex.continuous_ofReal.comp (continuous_apply j)) hReal)
  have hp (j : Fin 3) : Function.Periodic g (Pi.single j (2 * Real.pi)) := by
    intro x
    dsimp only [g, Q']
    have he := angular_pi_update_real x j
    rw [he, hPer]
  obtain ⟨P, hP⟩ := wannier_angular_continuous_torus_descend g hg hp
  refine ⟨P, hP, ?_⟩
  have hIdem (t : UnitAddTorus (Fin 3)) : P t * P t = P t := by
    obtain ⟨x,rfl⟩ := physical_torus_normalized_surjective t
    rw [hP]
    change physicalCellConj e (Q _) * physicalCellConj e (Q _) = physicalCellConj e (Q _)
    rw [← map_mul, (hFiber x).1]
  have hRank (t : UnitAddTorus (Fin 3)) : Module.finrank ℂ (P t).toLinearMap.range = r + 1 := by
    obtain ⟨x,rfl⟩ := physical_torus_normalized_surjective t
    rw [hP]
    change Module.finrank ℂ (physicalCellConj e (Q _)).toLinearMap.range = _
    rw [physical_cell_conj_range, LinearEquiv.finrank_map_eq, (hFiber x).2.2]
  refine (wannier_hilbert_intrinsic_localization_iff_flux_zero Q s hs hReal hHol hPer hFiber).trans
    ((show WannierHilbertThreeDimensionalLocalization (r + 1) Q s ↔
        WannierHilbertThreeDimensionalLocalization (r + 1) Q' s from ⟨
      physical_cell_three_localization_map e Q s, fun h => by
        simpa only [Q', physical_cell_conj_symm] using
          physical_cell_three_localization_map e.symm Q' s h⟩).trans ?_)
  exact wannier_physical_three_dimensional_localization_iff (Nat.succ_pos r) P Q' s hs hReal
    (fun x => (hP x).symm) hRank hIdem

/-- The single planar occupied-band trace flux classifies real-space
exponential localization after the physical cell unitary. -/
theorem wannier_two_dimensional_intrinsic_physical_localization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {r : ℕ}
    (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2))
    (Q : ℂ × ℂ → E →L[ℂ] E) (s : Set (ℂ × ℂ)) (hs : IsOpen s)
    (hReal : ∀ x y : ℝ, ((x : ℂ), (y : ℂ)) ∈ s) (hHol : AnalyticOnNhd ℂ Q s)
    (hX : ∀ y, Function.Periodic (fun x => Q (x,y)) (2 * Real.pi : ℂ))
    (hY : ∀ x, Function.Periodic (fun y => Q (x,y)) (2 * Real.pi : ℂ))
    (hFiber : ∀ x y : ℝ, Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
      Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1) :
    ∃ P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2)),
      (∀ x y : ℝ, P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
        e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (x,y))) ∧
      (WannierHilbertTwoFaceFluxZero Q ↔ WannierPhysicalBandLocalization (r + 1) P) := by
  let Q' (z : ℂ × ℂ) := physicalCellConj e (Q z)
  let g (x : Fin 2 → ℝ) := Q' (x 0,x 1)
  have hg : Continuous g := (physicalCellConj e).continuous.comp
    (hHol.continuousOn.comp_continuous (by fun_prop) (fun x => hReal (x 0) (x 1)))
  have hp (j : Fin 2) : Function.Periodic g (Pi.single j (2 * Real.pi)) := by
    intro x
    fin_cases j
    · simpa [g, Q', Pi.add_apply, Pi.single_eq_of_ne, Complex.ofReal_add, Complex.ofReal_mul] using
        congrArg (physicalCellConj e) (hX (x 1) (x 0))
    · simpa [g, Q', Pi.add_apply, Pi.single_eq_of_ne, Complex.ofReal_add, Complex.ofReal_mul] using
        congrArg (physicalCellConj e) (hY (x 0) (x 1))
  obtain ⟨P, hP⟩ := wannier_angular_continuous_torus_descend g hg hp
  have hPvec (x y : ℝ) :
      P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] = Q' (x,y) := by
    have he : (fun j => (((![x,y] : Fin 2 → ℝ) j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
        ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] := by
      funext j
      fin_cases j <;> rfl
    simpa only [he, g, Matrix.cons_val_zero, Matrix.cons_val_one] using hP ![x,y]
  refine ⟨P, hPvec, ?_⟩
  have hIdem (t : UnitAddTorus (Fin 2)) : P t * P t = P t := by
    obtain ⟨x,rfl⟩ := physical_torus_normalized_surjective t
    rw [hP]
    change physicalCellConj e (Q _) * physicalCellConj e (Q _) = physicalCellConj e (Q _)
    rw [← map_mul, (hFiber (x 0) (x 1)).1]
  have hRank (t : UnitAddTorus (Fin 2)) : Module.finrank ℂ (P t).toLinearMap.range = r + 1 := by
    obtain ⟨x,rfl⟩ := physical_torus_normalized_surjective t
    rw [hP]
    change Module.finrank ℂ (physicalCellConj e (Q _)).toLinearMap.range = _
    rw [physical_cell_conj_range, LinearEquiv.finrank_map_eq, (hFiber (x 0) (x 1)).2.2]
  refine (wannier_hilbert_two_dimensional_intrinsic_localization Q s hs hReal hHol hX hY hFiber).trans
    ((show WannierHilbertTwoDimensionalLocalization (r + 1) Q s ↔
        WannierHilbertTwoDimensionalLocalization (r + 1) Q' s from ⟨
      physical_cell_two_localization_map e Q s, fun h => by
        simpa only [Q', physical_cell_conj_symm] using
          physical_cell_two_localization_map e.symm Q' s h⟩).trans ?_)
  exact wannier_physical_two_dimensional_localization_iff (Nat.succ_pos r) P Q' s hs hReal
    (fun x y => (hPvec x y).symm) hRank hIdem


private theorem physical_ordinal_riesz_fiber {D E ι X : Type*} [TopologicalSpace X]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : D →L[ℂ] E) (H : X → D →L[ℂ] E) (hH : Continuous H)
    (hInj : Function.Injective J)
    (hSym : ∀ x u v, inner ℂ (H x u) (J v) = inner ℂ (J u) (H x v))
    (w : ℂ) (B : X → E →L[ℂ] D)
    (hL : ∀ x, B x ∘L (w • J - H x) = 1)
    (hR : ∀ x, (w • J - H x) ∘L B x = 1)
    (hCompact : ∀ x, IsCompactOperator (J ∘L B x))
    (b : X → HilbertBasis ι ℂ E) (u : X → ι → D) (eig : X → ι → ℝ)
    (hJ : ∀ x i, J (u x i) = b x i) (hEig : ∀ x i, H x (u x i) = (eig x i : ℂ) • b x i)
    (L : ℝ) (hLower : ∀ x i, L ≤ eig x i)
    (n₁ n₂ : ℕ) (α β : X → ℝ)
    (hGap : ∀ x, WannierOrdinalGap J (H x) n₁ (α x) ∧
      WannierOrdinalGap J (H x) n₂ (β x) ∧ α x < β x) :
    ∀ x,
      let R := wannierGraphRiesz J (H x)
        (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x))
      R * R = R ∧ IsSelfAdjoint R ∧ Module.finrank ℂ R.toLinearMap.range = n₂ - n₁ := by
  obtain ⟨hCount, _, _⟩ := wannier_ordinal_gap_geometry J H hH hInj hSym w B hL hR hCompact
    b u eig hJ hEig L hLower
  intro x
  let K (g : ℝ) := (wannier_fermi_occupied_finite J (H x) w (B x) (hL x) (hCompact x)
    (b x) (u x) (eig x) (hJ x) (hEig x) L g (hLower x)).toFinset
  have hK (g : ℝ) (i : ι) : i ∈ K g ↔ eig x i < g := Set.Finite.mem_toFinset _
  have hCardα : (K (α x)).card = n₁ := (hCount x (α x)).symm.trans (hGap x).1.2
  have hCardβ : (K (β x)).card = n₂ := (hCount x (β x)).symm.trans (hGap x).2.1.2
  have hNo (i : ι) : eig x i ≠ α x ∧ eig x i ≠ β x := by
    have hne : J (u x i) ≠ 0 := by rw [hJ]; exact (b x).orthonormal.ne_zero i
    exact ⟨fun h => (hGap x).1.1 (u x i) hne (by rw [hEig, hJ, h]),
      fun h => (hGap x).2.1.1 (u x i) hne (by rw [hEig, hJ, h])⟩
  let C := K (β x) \ K (α x)
  have hC (i : ι) : i ∈ C ↔ (eig x i : ℂ) ∈ Metric.ball (wannierGapCircleCenter (α x) (β x))
      (wannierGapCircleRadius (α x) (β x)) := by
    rw [(wannier_gap_circle_real_axis _ _ _ (hGap x).2.2).1]
    change i ∈ K (β x) \ K (α x) ↔ _
    rw [Finset.mem_sdiff, hK, hK, not_lt]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.2 (hNo i).1.symm, h.1⟩, fun h => ⟨h.2,h.1.le⟩⟩
  have hRes ζ (hζ : ζ ∈ Metric.sphere (wannierGapCircleCenter (α x) (β x))
      (wannierGapCircleRadius (α x) (β x))) : WannierGraphInvertible (ζ • J - H x) := by
    apply wannier_graph_invertible_off_complete_eigenvalues J (H x) hInj (hSym x) w ζ
      (B x) (hL x) (hR x) (hCompact x) (b x) (u x) (eig x) (hJ x) (hEig x)
    intro i he
    rw [he, (wannier_gap_circle_real_axis _ _ _ (hGap x).2.2).2] at hζ
    exact hζ.elim (hNo i).1 (hNo i).2
  obtain ⟨hI, hS, _, hRank⟩ := wannier_graph_riesz_hilbert_eigencluster J (H x) _
    (half_pos (sub_pos.mpr (hGap x).2.2)) hRes (b x) (u x) (eig x) (hJ x) (hEig x) C hC
  refine ⟨hI, hS, hRank.trans ?_⟩
  change (K (β x) \ K (α x)).card = n₂ - n₁
  rw [Finset.card_sdiff_of_subset (show K (α x) ⊆ K (β x) from fun i hi =>
    (hK _ i).mpr ((hK _ i).mp hi |>.trans (hGap x).2.2)), hCardβ, hCardα]

private lemma physical_ordinal_unitary_fiber {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U R : E →L[ℂ] E) (hU : IsUnit U) (hStar : star U = Ring.inverse U)
    (hIdem : R * R = R) (hSelf : IsSelfAdjoint R) :
    let Q := U * R * Ring.inverse U
    Q * Q = Q ∧ IsSelfAdjoint Q ∧
      Module.finrank ℂ Q.toLinearMap.range = Module.finrank ℂ R.toLinearMap.range := by
  let W := Ring.inverse U
  let Q := U * R * W
  have hWU : W * U = 1 := Ring.inverse_mul_cancel U hU
  have hQ : Q * Q = Q := by
    calc
      _ = U * R * (W * U) * R * W := by dsimp [Q]; noncomm_ring
      _ = _ := by rw [hWU, mul_one, mul_assoc U R R, hIdem] <;> rfl
  have hS : IsSelfAdjoint Q := by
    have hW : star W = U := by dsimp [W]; rw [← hStar, star_star]
    change star (U * R * W) = U * R * W
    simp only [star_mul, hW, hSelf.star_eq, hStar, ← mul_assoc, W]
  have hBack : (R * W) ∘L (U * R) = R := by
    change (R * W) * (U * R) = R
    calc
      _ = R * (W * U) * R := by noncomm_ring
      _ = R := by rw [hWU, mul_one, hIdem]
  have hForward : (U * R) ∘L (R * W) = Q := by
    change (U * R) * (R * W) = Q
    calc
      _ = U * (R * R) * W := by noncomm_ring
      _ = Q := by rw [hIdem] <;> rfl
  exact ⟨hQ, hS,
    (wannier_compressed_ranges_finrank_eq R Q (U * R) (R * W) hIdem hQ hBack hForward).symm⟩


private theorem physical_ordinal_face_flux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R Q U : (Fin 3 → ℂ) → E →L[ℂ] E) (s : Set (Fin 3 → ℂ))
    (hHol : AnalyticOnNhd ℂ Q s) (hU : ∀ z, AnalyticAt ℂ U z)
    (hUnit : ∀ z, IsUnit (U z)) (T : Fin 3 → E ≃L[ℂ] E)
    (hTriv : ∀ z j, U (Function.update z j (z j + 2 * Real.pi)) *
      (T j).toContinuousLinearMap = U z)
    (hPer : ∀ z j, Q (Function.update z j (z j + 2 * Real.pi)) = Q z)
    (f : ℝ × ℝ → (Fin 3 → ℂ)) (hf : ContDiff ℝ 2 f) (i j : Fin 3)
    (hX : ∀ p, f (p + (1,0)) = Function.update (f p) i (f p i + 2 * Real.pi))
    (hY : ∀ p, f (p + (0,1)) = Function.update (f p) j (f p j + 2 * Real.pi))
    (hFace : ∀ p, f p ∈ s ∧ Q (f p) = U (f p) * R (f p) * Ring.inverse (U (f p)) ∧
      Q (f p) * Q (f p) = Q (f p) ∧ IsSelfAdjoint (Q (f p)) ∧
      FiniteDimensional ℂ (Q (f p)).toLinearMap.range) :
    (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature
      (fun x => R (f x)) (1,0) (0,1) p) =
    ∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature
      (fun x => Q (f x)) (1,0) (0,1) p := by
  have hQdiff : ContDiff ℝ 2 (fun p => Q (f p)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hHol (f p) (hFace p).1).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  have hUdiff : ContDiff ℝ 2 (fun p => U (f p)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hU (f p)).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  apply wannier_bloch_phase_face_flux _ _ _ hQdiff hUdiff (fun p => hUnit (f p))
    (fun p => (hFace p).2.1) ?_ (fun p => (hFace p).2.2.1) (fun p => (hFace p).2.2.2.1)
    ?_ ?_ (fun p => (hFace p).2.2.2.2)
  · rintro _ (rfl | rfl)
    · exact ⟨T i, fun p => by rw [hX, hTriv]⟩
    · exact ⟨T j, fun p => by rw [hY, hTriv]⟩
  · intro p
    change Q (f (p + (1,0))) = Q (f p)
    rw [hX, hPer]
  · intro p
    change Q (f (p + (0,1))) = Q (f p)
    rw [hY, hPer]

/-- A planar isolated ordinal cluster of the periodic Schrödinger operator
has exponentially localized orthonormal generators on Euclidean space
exactly when the trace flux of the original Riesz projector vanishes. -/
theorem wannier_planar_schrodinger_physical_ordinal_localization
    (V : C(UnitAddTorus (Fin 2), ℝ)) (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let E := WannierPlanarFourierCoefficients
    let m : ℝ := ‖wannierPlanarFourierPotential V‖ + 1
    let hm : 0 < m := by dsimp [m]; positivity
    let J := wannierPlanarFreeInclusion (0, 0) m hm
    let H := wannierPlanarSchrodingerGraph V m hm
    let U := wannierPlanarFourierPhase
    ∀ (hIsolated : ∀ x : ℝ × ℝ, (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (H (x.1, x.2)) n₂ c)),
    ∃ (α β : ℝ × ℝ → ℝ) (r : ℕ)
      (Q : ℂ × ℂ → E →L[ℂ] E) (t : Set (ℂ × ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ x : ℝ × ℝ, WannierOrdinalGap J (H (x.1, x.2)) n₁ (α x) ∧
        WannierOrdinalGap J (H (x.1, x.2)) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ (x : ℝ × ℝ), let z : ℂ × ℂ := (x.1, x.2)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      (∀ y, Function.Periodic (fun x => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      (∀ x, Function.Periodic (fun y => Q (x, y)) (2 * Real.pi : ℂ)) ∧
      ∃ (e : E ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 2))
        (P : C(UnitAddTorus (Fin 2), WannierReferenceCellL2 (Fin 2) →L[ℂ] WannierReferenceCellL2 (Fin 2))),
        (∀ u, e (wannierPlanarFourierTransform u) =ᵐ[(volume : Measure (Fin 2 → ℝ)).restrict
          (wannierPhysicalCell 0)] fun x => u (fun j => (x j : UnitAddCircle))) ∧
        (∀ x y : ℝ, P ![((x / (2 * Real.pi) : ℝ) : UnitAddCircle), ((y / (2 * Real.pi) : ℝ) : UnitAddCircle)] =
          e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (x,y))) ∧
        n₂ - n₁ = r + 1 ∧
        (let A (p : ℝ × ℝ) := (2 * Real.pi * p.1, 2 * Real.pi * p.2)
         let R (p : ℝ × ℝ) := wannierGraphRiesz J (H ((A p).1, (A p).2))
          (wannierGapCircleCenter (α (A p)) (β (A p)))
          (wannierGapCircleRadius (α (A p)) (β (A p)))
         (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature R (1,0) (0,1) p) = 0 ↔
          WannierPhysicalBandLocalization (r + 1) P) := by
  intro E m hm J H U hIsolated
  obtain ⟨α, β, _, Q, t, hα, hβ, hGap, ht, hHol, hReal, hX, hY, _⟩ :=
    wannier_planar_schrodinger_ordinal_cluster_localization V n₁ n₂ hn hIsolated
  have hmV : ‖wannierPlanarFourierPotential V‖ < m := by dsimp [m]; linarith
  have hData (x : ℝ × ℝ) := wannier_planar_schrodinger_spectral_data V m hm hmV x
  have hInj := (hData (0,0)).1
  have hSym := fun x => (hData x).2.1
  choose B hL hR hCompact b u eig hJ hEig hLower using fun x => (hData x).2.2
  let A (x : ℝ × ℝ) := H (x.1,x.2)
  have hA : Continuous A :=
    (continuous_iff_continuousAt.mpr fun z => (wannier_planar_schrodinger_graph_analytic V m hm z).continuousAt).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd))
  have hRiesz := physical_ordinal_riesz_fiber J A hA hInj hSym (-(m : ℂ)) B hL hR hCompact
    b u eig hJ hEig (-‖wannierPlanarFourierPotential V‖) hLower n₁ n₂ α β hGap
  obtain ⟨_, T, _, _, hTriv, hU, hUnit, hUnitary⟩ := wannier_planar_schrodinger_bloch_covariance V m hm
  let r := n₂ - n₁ - 1
  have hr : n₂ - n₁ = r + 1 := by dsimp [r]; omega
  have hFiber (x y : ℝ) : Q (x,y) * Q (x,y) = Q (x,y) ∧ IsSelfAdjoint (Q (x,y)) ∧
      Module.finrank ℂ (Q (x,y)).toLinearMap.range = r + 1 := by
    let R := wannierGraphRiesz J (H (x,y)) (wannierGapCircleCenter (α (x,y)) (β (x,y)))
      (wannierGapCircleRadius (α (x,y)) (β (x,y)))
    have h : R * R = R ∧ IsSelfAdjoint R ∧ Module.finrank ℂ R.toLinearMap.range = n₂ - n₁ := hRiesz (x,y)
    have hu := physical_ordinal_unitary_fiber (U (x,y)) R (hUnit (x,y)) (hUnitary x y) h.1 h.2.1
    let F (P : E →L[ℂ] E) : Prop := P * P = P ∧ IsSelfAdjoint P ∧
      Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ R.toLinearMap.range
    have hEq : Q (x,y) = U (x,y) * R * Ring.inverse (U (x,y)) := (hReal (x,y)).2
    have hQ : F (Q (x,y)) := (congrArg F hEq).mpr hu
    exact ⟨hQ.1, hQ.2.1, hQ.2.2.trans (h.2.2.trans hr)⟩
  obtain ⟨e, hCell⟩ := wannier_planar_fourier_reference_cell
  obtain ⟨P, hP, hLoc⟩ := wannier_two_dimensional_intrinsic_physical_localization e Q t ht
    (fun x y => (hReal (x,y)).1) hHol hX hY hFiber
  let f (p : ℝ × ℝ) : ℂ × ℂ := ((2 * Real.pi * p.1 : ℝ), (2 * Real.pi * p.2 : ℝ))
  let R (p : ℝ × ℝ) := wannierGraphRiesz J (H (f p))
    (wannierGapCircleCenter (α (2 * Real.pi * p.1, 2 * Real.pi * p.2))
      (β (2 * Real.pi * p.1, 2 * Real.pi * p.2)))
    (wannierGapCircleRadius (α (2 * Real.pi * p.1, 2 * Real.pi * p.2))
      (β (2 * Real.pi * p.1, 2 * Real.pi * p.2)))
  have hf : ContDiff ℝ 2 f :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd))
  have hQdiff : ContDiff ℝ 2 (Q ∘ f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hHol (f p) (hReal (2 * Real.pi * p.1, 2 * Real.pi * p.2)).1).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  have hUdiff : ContDiff ℝ 2 (U ∘ f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact (((hU (f p)).restrictScalars (𝕜 := ℝ)).contDiffAt).comp p hf.contDiffAt
  have hx (p : ℝ × ℝ) : f (p + (1,0)) = ((f p).1 + 2 * Real.pi, (f p).2) := by
    apply Prod.ext <;> simp [f, Complex.ofReal_mul, Complex.ofReal_add, mul_add]
  have hy (p : ℝ × ℝ) : f (p + (0,1)) = ((f p).1, (f p).2 + 2 * Real.pi) := by
    apply Prod.ext <;> simp [f, Complex.ofReal_mul, Complex.ofReal_add, mul_add]
  have hFlux := wannier_bloch_phase_face_flux R (Q ∘ f) (U ∘ f) hQdiff hUdiff
    (fun p => hUnit (f p)) (fun p => (hReal (2 * Real.pi * p.1, 2 * Real.pi * p.2)).2)
    (fun d hd => by
      rcases hd with rfl | rfl
      · refine ⟨T 0, fun p => ?_⟩
        rw [Function.comp_apply, hx]
        simpa [Function.update] using hTriv ![(f p).1,(f p).2,0] 0
      · refine ⟨T 1, fun p => ?_⟩
        rw [Function.comp_apply, hy]
        simpa [Function.update] using hTriv ![(f p).1,(f p).2,0] 1)
    (fun p => (hFiber (2 * Real.pi * p.1) (2 * Real.pi * p.2)).1)
    (fun p => (hFiber (2 * Real.pi * p.1) (2 * Real.pi * p.2)).2.1)
    (fun p => by simp only [Function.comp_apply, hx]; exact hX (f p).2 (f p).1)
    (fun p => by simp only [Function.comp_apply, hy]; exact hY (f p).1 (f p).2)
    (fun p => Module.finite_of_finrank_pos (by
      change 0 < Module.finrank ℂ (Q (f p)).toLinearMap.range
      have hRank : Module.finrank ℂ (Q (f p)).toLinearMap.range = r + 1 :=
        (hFiber (2 * Real.pi * p.1) (2 * Real.pi * p.2)).2.2
      rw [hRank]
      positivity))
  refine ⟨α, β, r, Q, t, hα, hβ, hGap, ht, hHol, hReal, hX, hY, e, P, hCell, hP, hr, ?_⟩
  change (∫ p in Icc ((0,0) : ℝ × ℝ) (1,1), wannierHilbertTraceCurvature R (1,0) (0,1) p) = 0 ↔ _
  rw [hFlux]
  exact hLoc

private lemma physical_parent_potential_symmetric (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V) :
    (wannierFourierPhysicalPotential (fun x => (V x : ℂ)) (Complex.continuous_ofReal.comp hV)).IsSymmetric := by
  let μ := wannierFourierCellMeasure
  let W := wannierFourierPhysicalPotential (fun x => (V x : ℂ)) (Complex.continuous_ofReal.comp hV)
  intro f g
  change inner ℂ (W f) g = inner ℂ f (W g)
  let a : C(Fin 3 → unitInterval, ℂ) :=
    ⟨fun x => (V (fun j => (x j : ℝ)) : ℂ),
      Complex.continuous_ofReal.comp (hV.comp (continuous_pi fun _ => continuous_subtypeVal.comp (continuous_apply _)))⟩
  have hAE (u : Lp ℂ 2 μ) : W u =ᵐ[μ] fun x => (V (fun j => (x j : ℝ)) : ℂ) * u x := by
    have hMem : MemLp (fun x => a x * u x) 2 μ :=
      (Lp.memLp u).of_le_mul (a.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm x) (norm_nonneg _))
    exact hMem.coeFn_toLp
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hAE f, hAE g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma physical_parent_cell_phase_unit (μ : Measure (Fin 3 → unitInterval))
    (z : Fin 3 → ℂ) : IsUnit (wannierCellBlochPhase μ wannierUnitCubeCoordinates z) := by
  let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
  have hMul (w : Fin 3 → ℂ) : U w * U (-w) = 1 := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    change U w (U (-w) f) =ᵐ[μ] f
    filter_upwards [wannier_cell_bloch_phase_ae μ wannierUnitCubeCoordinates w (U (-w) f),
      wannier_cell_bloch_phase_ae μ wannierUnitCubeCoordinates (-w) f] with x h₁ h₂
    let a := ∑ k, w k * (I * (wannierUnitCubeCoordinates k x : ℂ))
    let b := ∑ k, (-w) k * (I * (wannierUnitCubeCoordinates k x : ℂ))
    have hab : b = -a := by simp [a, b, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    change U w (U (-w) f) x = f x
    rw [h₁, h₂]
    change Complex.exp a * (Complex.exp b * f x) = f x
    rw [← mul_assoc, ← Complex.exp_add, hab, add_neg_cancel, Complex.exp_zero, one_mul]
  exact ⟨⟨U z, U (-z), hMul z, by simpa only [neg_neg] using hMul (-z)⟩, rfl⟩

/-- A three-dimensional isolated ordinal cluster of the periodic
Schrödinger operator has real-space exponentially localized Wannier
basis generators exactly when all three fluxes of the original Riesz projector vanish. -/
theorem wannier_real_periodic_schrodinger_physical_ordinal_localization
    (V : (Fin 3 → ℝ) → ℝ) (hV : Continuous V)
    (n₁ n₂ : ℕ) (hn : n₁ < n₂) :
    let μ := wannierFourierCellMeasure
    let V₀ := fun x => (V x : ℂ)
    let hV₀ := Complex.continuous_ofReal.comp hV
    let core := wannierPeriodicSchrodingerCore μ V₀ hV₀
    let D := wannierSchrodingerGraphDomain core
    let J := wannierSchrodingerInclusion core
    let H := wannierBlochGraphPolynomial J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
    let A (x : Fin 3 → ℝ) := H (fun i => (x i : ℂ))
    ∀ (hIsolated : ∀ x, (∃ c, WannierOrdinalGap J (A x) n₁ c) ∧
      (∃ c, WannierOrdinalGap J (A x) n₂ c)),
    let U := wannierCellBlochPhase μ wannierUnitCubeCoordinates
    ∃ (α β : (Fin 3 → ℝ) → ℝ) (r : ℕ)
      (Q : (Fin 3 → ℂ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (t : Set (Fin 3 → ℂ)),
      Continuous α ∧ Continuous β ∧
      (∀ j, Function.Periodic α (Pi.single j (2 * Real.pi))) ∧
      (∀ j, Function.Periodic β (Pi.single j (2 * Real.pi))) ∧
      (∀ x, WannierOrdinalGap J (A x) n₁ (α x) ∧ WannierOrdinalGap J (A x) n₂ (β x) ∧ α x < β x) ∧
      IsOpen t ∧ AnalyticOnNhd ℂ Q t ∧
      (∀ z k, Q (Function.update z k (z k + 2 * Real.pi)) = Q z) ∧
      (∀ x : Fin 3 → ℝ, let z := fun i => (x i : ℂ)
        z ∈ t ∧ Q z = U z * wannierGraphRiesz J (H z)
          (wannierGapCircleCenter (α x) (β x)) (wannierGapCircleRadius (α x) (β x)) *
          Ring.inverse (U z)) ∧
      ∃ (e : Lp ℂ 2 μ ≃ₗᵢ[ℂ] WannierReferenceCellL2 (Fin 3))
        (F : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))))
        (P : C(UnitAddTorus (Fin 3), WannierReferenceCellL2 (Fin 3) →L[ℂ] WannierReferenceCellL2 (Fin 3))),
        (∀ u, F u =ᵐ[volume] fun t => u (wannierFourierCubeRepresentative t)) ∧
        (∀ u, e u =ᵐ[(volume : Measure (Fin 3 → ℝ)).restrict (wannierPhysicalCell 0)]
          fun x => F u (fun j => (x j : UnitAddCircle))) ∧
        (∀ x : Fin 3 → ℝ, P (fun j => ((x j / (2 * Real.pi) : ℝ) : UnitAddCircle)) =
          e.toContinuousLinearEquiv.conjContinuousAlgEquiv (Q (fun j => (x j : ℂ)))) ∧
        n₂ - n₁ = r + 1 ∧
        (let R (p : ℝ × (ℝ × ℝ)) :=
          let z := wannierGappedMomentum p
          let x := fun j => (z j).re
          wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
            (wannierGapCircleRadius (α x) (β x))
         WannierHilbertThreeFaceFluxZero R ↔ WannierPhysicalBandLocalization (r + 1) P) := by
  intro μ V₀ hV₀ core D J H A hIsolated U
  obtain ⟨α, β, _, Q, t, hα, hβ, hαper, hβper, hGap, ht, hHol, hPer, hReal, _, _⟩ :=
    wannier_real_periodic_schrodinger_ordinal_cluster_localization V hV n₁ n₂ hn hIsolated
  let x₀ : Fin 3 → ℝ := 0
  letI : CompleteSpace D :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℂ core)).isComplete.completeSpace_coe
  obtain ⟨e, hCoord⟩ := wannier_physical_fiber_resolvent_coordinates V₀ hV₀
  let W := wannierFourierPhysicalPotential V₀ hV₀
  let Vc := e.toContinuousLinearEquiv.conjContinuousAlgEquiv W
  let m : ℝ := ‖Vc‖ + 1
  have hm : 0 < m := by dsimp [m]; positivity
  have hmV : ‖Vc‖ < m := by dsimp [m]; linarith
  let Jf (k : Fin 3 → ℝ) := wannierPeriodicFreeInclusion k m hm
  let Af (k : Fin 3 → ℝ) := 1 - (m : ℂ) • Jf k + Vc ∘L Jf k
  choose S hS using fun k => hCoord k m hm
  have hJ (k : Fin 3 → ℝ) (v : D) : e (J v) = Jf k (S k v) := (hS k v).1
  have hH (k : Fin 3 → ℝ) (v : D) : e (A k v) = Af k (S k v) := (hS k v).2
  have hVsym : Vc.IsSymmetric := by
    intro f g
    have hs := physical_parent_potential_symmetric V hV
    change inner ℂ (e (W (e.symm f))) g = inner ℂ f (e (W (e.symm g)))
    have h₁ := e.inner_map_map (W (e.symm f)) (e.symm g)
    have h₂ := e.inner_map_map (e.symm f) (W (e.symm g))
    rw [e.apply_symm_apply] at h₁ h₂
    exact h₁.trans ((hs (e.symm f) (e.symm g)).trans h₂.symm)
  have hData (k : Fin 3 → ℝ) := wannier_fourier_fiber_natural_spectral_data k m hm Vc hVsym hmV
  have hSym (k : Fin 3 → ℝ) (v w : D) : inner ℂ (A k v) (J w) = inner ℂ (J v) (A k w) := by
    rw [← e.inner_map_map (A k v) (J w), ← e.inner_map_map (J v) (A k w)]
    rw [hH k v, hJ k w, hJ k v, hH k w]
    exact (hData k).1 (S k v) (S k w)
  have hPhys (k : Fin 3 → ℝ) :
      ∃ B : Lp ℂ 2 μ →L[ℂ] D, B ∘L ((-(m : ℂ)) • J - A k) = 1 ∧
        ((-(m : ℂ)) • J - A k) ∘L B = 1 ∧ IsCompactOperator (J ∘L B) ∧
        ∃ (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (u : ℕ → D) (eig : ℕ → ℝ),
          (∀ i, J (u i) = b i) ∧ (∀ i, A k (u i) = (eig i : ℂ) • b i) ∧
          ∀ i, -‖Vc‖ ≤ eig i := by
    obtain ⟨Bk, hLk, hRk, hCk, bk, uk, ek, hLift, hEig, hLow⟩ := (hData k).2
    obtain ⟨⟨B, hL, hR, hC⟩, b, u, hLb, hEb⟩ :=
      wannier_graph_spectral_data_transport J (A k) (Jf k) (Af k) (S k) e (hJ k) (hH k)
        (-(m : ℂ)) Bk hLk hRk hCk bk uk ek hLift hEig
    exact ⟨B, hL, hR, hC, b, u, ek, hLb, hEb, hLow⟩
  choose B hL hR hC b u eig hLift hEig hLow using hPhys
  have hInj : Function.Injective J := wannier_graph_inclusion_injective_of_eigenbasis J (A x₀)
    (-(m : ℂ)) ⟨B x₀, hL x₀, hR x₀⟩ (b x₀) (u x₀) (eig x₀) (hLift x₀) (hEig x₀)
  have hAnalytic : ∀ z, AnalyticAt ℂ H z :=
    wannier_bloch_graph_polynomial_analytic J (wannierSchrodingerHamiltonian core)
      (wannierSchrodingerMomentum core)
  have hCont : Continuous A :=
    (continuous_iff_continuousAt.mpr fun z => (hAnalytic z).continuousAt).comp
      (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  have hRiesz := physical_ordinal_riesz_fiber J A hCont hInj hSym (-(m : ℂ)) B hL hR hC
    b u eig hLift hEig (-‖Vc‖) hLow n₁ n₂ α β hGap
  let r := n₂ - n₁ - 1
  have hr : n₂ - n₁ = r + 1 := by dsimp [r]; omega
  have hFiber (x : Fin 3 → ℝ) : let z := fun j => (x j : ℂ)
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧
        Module.finrank ℂ (Q z).toLinearMap.range = r + 1 := by
    let z : Fin 3 → ℂ := fun j => x j
    let R := wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
      (wannierGapCircleRadius (α x) (β x))
    have h : R * R = R ∧ IsSelfAdjoint R ∧ Module.finrank ℂ R.toLinearMap.range = n₂ - n₁ := hRiesz x
    have hu := physical_ordinal_unitary_fiber (U z) R (physical_parent_cell_phase_unit μ z)
      (wannier_cell_bloch_phase_unitary μ wannierUnitCubeCoordinates x) h.1 h.2.1
    let F (P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop := P * P = P ∧ IsSelfAdjoint P ∧
      Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ R.toLinearMap.range
    have hEq : Q z = U z * R * Ring.inverse (U z) := (hReal x).2
    have hQ : F (Q z) := (congrArg F hEq).mpr hu
    exact ⟨hQ.1, hQ.2.1, hQ.2.2.trans (h.2.2.trans hr)⟩
  obtain ⟨Ecell, F, hF, hCell⟩ := wannier_three_cube_reference_cell
  obtain ⟨P, hP, hLoc⟩ := wannier_three_dimensional_intrinsic_physical_localization Ecell Q t ht
    (fun x => (hReal x).1) hHol hPer hFiber
  let R (z : Fin 3 → ℂ) :=
    let x := fun j => (z j).re
    wannierGraphRiesz J (H z) (wannierGapCircleCenter (α x) (β x))
      (wannierGapCircleRadius (α x) (β x))
  have hFace (x : Fin 3 → ℝ) : let z : Fin 3 → ℂ := fun j => x j
      z ∈ t ∧ Q z = U z * R z * Ring.inverse (U z) ∧
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ FiniteDimensional ℂ (Q z).toLinearMap.range := by
    refine ⟨(hReal x).1, ?_, (hFiber x).1, (hFiber x).2.1, ?_⟩
    · simpa [R] using (hReal x).2
    · exact Module.finite_of_finrank_pos (by rw [(hFiber x).2.2]; positivity)
  let f₁ (p : ℝ × ℝ) := wannierGappedMomentum (0,p)
  let f₂ (p : ℝ × ℝ) := wannierGappedMomentum (p.1,p.2,0)
  let f₃ (p : ℝ × ℝ) := wannierGappedMomentum (p.1,0,p.2)
  have hShift₁x (p : ℝ × ℝ) : f₁ (p+(1,0)) = Function.update (f₁ p) 1 (f₁ p 1+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₁, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₁y (p : ℝ × ℝ) : f₁ (p+(0,1)) = Function.update (f₁ p) 2 (f₁ p 2+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₁, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₂x (p : ℝ × ℝ) : f₂ (p+(1,0)) = Function.update (f₂ p) 0 (f₂ p 0+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₂, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₂y (p : ℝ × ℝ) : f₂ (p+(0,1)) = Function.update (f₂ p) 1 (f₂ p 1+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₂, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₃x (p : ℝ × ℝ) : f₃ (p+(1,0)) = Function.update (f₃ p) 0 (f₃ p 0+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₃, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hShift₃y (p : ℝ × ℝ) : f₃ (p+(0,1)) = Function.update (f₃ p) 2 (f₃ p 2+2*Real.pi) := by
    funext i
    fin_cases i <;> simp [f₃, wannierGappedMomentum, Function.update, mul_add, Complex.ofReal_add,
      Complex.ofReal_mul]
  have hDiffMomentum : ContDiff ℝ 2 wannierGappedMomentum := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hRealMomentum (p : ℝ × (ℝ × ℝ)) :
      (fun j => (((wannierGappedMomentum p j).re : ℝ) : ℂ)) = wannierGappedMomentum p := by
    funext j
    fin_cases j <;> simp [wannierGappedMomentum]
  have hFaceMomentum (p : ℝ × (ℝ × ℝ)) : let z := wannierGappedMomentum p
      z ∈ t ∧ Q z = U z * R z * Ring.inverse (U z) ∧
        Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ FiniteDimensional ℂ (Q z).toLinearMap.range := by
    let F (z : Fin 3 → ℂ) : Prop := z ∈ t ∧ Q z = U z * R z * Ring.inverse (U z) ∧
      Q z * Q z = Q z ∧ IsSelfAdjoint (Q z) ∧ FiniteDimensional ℂ (Q z).toLinearMap.range
    exact (congrArg F (hRealMomentum p)).mp (hFace (fun j => (wannierGappedMomentum p j).re))
  let T := wannierCellBlochTranslation μ wannierUnitCubeCoordinates
  have hGauge := physical_ordinal_face_flux R Q U t hHol
    (wannier_cell_bloch_phase_analytic μ wannierUnitCubeCoordinates) (physical_parent_cell_phase_unit μ)
    T (wannier_cell_bloch_phase_trivializes μ wannierUnitCubeCoordinates) hPer
  have hDiff₁ : ContDiff ℝ 2 f₁ := hDiffMomentum.comp
    (show ContDiff ℝ 2 (fun p : ℝ × ℝ => ((0 : ℝ), p)) by fun_prop)
  have hDiff₂ : ContDiff ℝ 2 f₂ := hDiffMomentum.comp
    (show ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ))) by fun_prop)
  have hDiff₃ : ContDiff ℝ 2 f₃ := hDiffMomentum.comp
    (show ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1, (0 : ℝ), p.2)) by fun_prop)
  have hFlux₁ := hGauge f₁ hDiff₁ 1 2 hShift₁x hShift₁y (fun p => hFaceMomentum (0,p))
  have hFlux₂ := hGauge f₂ hDiff₂ 0 1 hShift₂x hShift₂y (fun p => hFaceMomentum (p.1,p.2,0))
  have hFlux₃ := hGauge f₃ hDiff₃ 0 2 hShift₃x hShift₃y (fun p => hFaceMomentum (p.1,0,p.2))
  refine ⟨α, β, r, Q, t, hα, hβ, hαper, hβper, hGap, ht, hHol, hPer, hReal,
    Ecell, F, P, hF, hCell, hP, hr, ?_⟩
  change WannierHilbertThreeFaceFluxZero (fun p => R (wannierGappedMomentum p)) ↔ _
  unfold WannierHilbertThreeFaceFluxZero at hLoc ⊢
  rw [hFlux₁, hFlux₂, hFlux₃]
  exact hLoc

end Coelestis.SolidElectronic
