import Coelestis.SolidElectronic.WannierPhysicalCellLocalization
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# BS-15 · Physical coordinates for a Bravais lattice

An arbitrary invertible linear direct basis carries integer translations
to the Bravais lattice. Determinant-normalized pullback is unitary on
Lebesgue (L²). Comparison of position norms preserves the existence
of a positive exponential localization weight.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eqs. (1)–(3),
doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set MeasureTheory Filter
open scoped Classical InnerProduct ENNReal

/-- Volume of the fundamental parallelepiped of the direct basis. -/
noncomputable def wannierBravaisCovolume {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : ℝ :=
  |LinearMap.det A.toLinearEquiv.toLinearMap|

/-- An invertible direct basis has positive covolume. -/
theorem wannier_bravais_covolume_pos {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) : 0 < wannierBravaisCovolume A := by
  exact abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero

/-- The pushforward of Lebesgue measure has reciprocal-covolume density. -/
theorem wannier_bravais_map_volume {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    Measure.map A (volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (wannierBravaisCovolume A)⁻¹ • volume := by
  change Measure.map A.toLinearEquiv.toLinearMap volume = _
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi A.toLinearEquiv.isUnit_det'.ne_zero]
  rw [wannierBravaisCovolume, abs_inv]

private lemma bravais_covolume_symm {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    wannierBravaisCovolume A.symm = (wannierBravaisCovolume A)⁻¹ := by
  unfold wannierBravaisCovolume
  rw [show A.symm.toLinearEquiv = A.toLinearEquiv.symm from rfl, LinearEquiv.det_coe_symm, abs_inv]

private lemma bravais_measurePreserving {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    MeasurePreserving A (volume : Measure (Fin d → ℝ))
      (ENNReal.ofReal (wannierBravaisCovolume A)⁻¹ • volume) :=
  ⟨A.continuous.measurable, wannier_bravais_map_volume A⟩

private lemma bravais_comp_ae {d : ℕ} {p : (Fin d → ℝ) → Prop}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (A x) :=
  (bravais_measurePreserving A).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure h (ENNReal.ofReal (wannierBravaisCovolume A)⁻¹))

private lemma bravais_pullback_mem {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    MemLp (fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x)) 2 volume := by
  have h := ((Lp.memLp f).smul_measure
    (c := ENNReal.ofReal (wannierBravaisCovolume A)⁻¹) ENNReal.ofReal_ne_top).comp_measurePreserving
    (bravais_measurePreserving A)
  change MemLp ((Real.sqrt (wannierBravaisCovolume A) : ℂ) •
    ((f : (Fin d → ℝ) → ℂ) ∘ A)) 2 volume
  exact h.const_smul (Real.sqrt (wannierBravaisCovolume A) : ℂ)

private noncomputable def bravaisPull {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) :=
  (bravais_pullback_mem A f).toLp _

private lemma bravais_pull_ae {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    bravaisPull A f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x) :=
  MemLp.coeFn_toLp (bravais_pullback_mem A f)

private lemma bravais_pull_inner {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (f g : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    inner ℂ (bravaisPull A f) (bravaisPull A g) = inner ℂ f g := by
  let C := wannierBravaisCovolume A
  have hC : 0 < C := wannier_bravais_covolume_pos A
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (C : ℂ) * inner ℂ (f (A x)) (g (A x)) := by
      apply integral_congr_ae
      filter_upwards [bravais_pull_ae A f, bravais_pull_ae A g] with x hf hg
      rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hs : (Real.sqrt C : ℂ) * (Real.sqrt C : ℂ) = (C : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hC.le]
      rw [← hs]
      ring
    _ = (C : ℂ) * ∫ x, inner ℂ (f (A x)) (g (A x)) := by
      simpa only [smul_eq_mul] using
        (integral_smul (C : ℂ) (fun x => inner ℂ (f (A x)) (g (A x))))
    _ = _ := by
      let e := A.toHomeomorph.toMeasurableEquiv
      have he : MeasurePreserving e (volume : Measure (Fin d → ℝ))
          (ENNReal.ofReal C⁻¹ • volume) := bravais_measurePreserving A
      let P (x : Fin d → ℝ) : ℂ := inner ℂ (f x) (g x)
      have hCV : (∫ x, P (e x) ∂volume) =
          ∫ x, P x ∂(ENNReal.ofReal C⁻¹ • volume) :=
        MeasurePreserving.integral_comp' (f := e) he P
      change (C : ℂ) * (∫ x, P (e x) ∂volume) = ∫ x, P x ∂volume
      rw [hCV,
        integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hC.le),
        Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hC.ne'), one_mul]

/-- Pullback by a direct basis, with the square root of its covolume,
is unitary on physical (L²). -/
theorem wannier_bravais_physical_coordinates {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    ∃ T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)),
      ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x) := by
  let X := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
  let L : X →ₗ[ℂ] X := {
    toFun := bravaisPull A
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [bravais_pull_ae A (f + g), Lp.coeFn_add (bravaisPull A f) (bravaisPull A g),
        bravais_pull_ae A f, bravais_pull_ae A g, bravais_comp_ae A (Lp.coeFn_add f g)]
        with x hfg hsum hf hg he
      rw [hfg, hsum, Pi.add_apply, hf, hg, he, Pi.add_apply, mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [bravais_pull_ae A (c • f), Lp.coeFn_smul c (bravaisPull A f),
        bravais_pull_ae A f, bravais_comp_ae A (Lp.coeFn_smul c f)] with x hcf hsm hf he
      rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, hf, he, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring }
  have hNorm (f : X) : ‖L f‖ = ‖f‖ := by
    have h := congrArg Complex.re (bravais_pull_inner A f f)
    change RCLike.re (inner ℂ (L f) (L f)) = RCLike.re (inner ℂ f f) at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((norm_sq_eq_re_inner (𝕜 := ℂ) (L f)).trans
        (h.trans (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm))
  let I : X →ₗᵢ[ℂ] X := ⟨L, hNorm⟩
  have hSurj : Function.Surjective I := by
    intro f
    refine ⟨bravaisPull A.symm f, ?_⟩
    apply Lp.ext
    filter_upwards [bravais_pull_ae A (bravaisPull A.symm f),
      bravais_comp_ae A (bravais_pull_ae A.symm f)] with x h₁ h₂
    change bravaisPull A (bravaisPull A.symm f) x = f x
    rw [h₁, h₂, A.symm_apply_apply, ← mul_assoc, ← Complex.ofReal_mul, bravais_covolume_symm,
      Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr (wannier_bravais_covolume_pos A)).ne',
      Complex.ofReal_one, one_mul]
  exact ⟨LinearIsometryEquiv.ofSurjective I hSurj, bravais_pull_ae A⟩

/-- Physical translation by a Bravais lattice vector becomes integer
translation in the normalized coordinates. -/
theorem wannier_bravais_physical_translation {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (n : Fin d → ℤ) (f g : Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hg : g =ᵐ[volume] fun x => f (x - A (fun j => (n j : ℝ)))) :
    T g =ᵐ[volume] fun x => T f (x - fun j => (n j : ℝ)) := by
  let a : Fin d → ℝ := fun j => (n j : ℝ)
  have hShift : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      T f (x - a) = (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A (x - a)) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (-a)).quasiMeasurePreserving.ae (hT f)
  filter_upwards [hT g, bravais_comp_ae A hg, hShift] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_sub]

private lemma bravais_radius_le {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (x : Fin d → ℝ) :
    wannierPhysicalRadius (A x) ≤ (1 + (d : ℝ) * ‖A.toContinuousLinearMap‖) *
      wannierPhysicalRadius x := by
  have hx : ‖x‖ ≤ wannierPhysicalRadius x := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ j)
  have hy : wannierPhysicalRadius (A x) ≤ (d : ℝ) * ‖A x‖ := by
    unfold wannierPhysicalRadius
    calc
      _ ≤ ∑ _j : Fin d, ‖A x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [← Real.norm_eq_abs]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg (A x))).mp le_rfl j
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (d : ℝ) * ‖A x‖ := hy
    _ ≤ (d : ℝ) * (‖A.toContinuousLinearMap‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm x) (by positivity)
    _ ≤ (d : ℝ) * (‖A.toContinuousLinearMap‖ * wannierPhysicalRadius x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) (by positivity)
    _ ≤ _ := by
      have hr : 0 ≤ wannierPhysicalRadius x := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [add_mul, one_mul, mul_assoc]
      linarith

/-- The physical Bravais translation relation is equivalent to the
integer translation relation after pullback. -/
theorem wannier_bravais_physical_translation_iff {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (n : Fin d → ℤ) (f g : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    (g =ᵐ[volume] fun x => f (x - A (fun j => (n j : ℝ)))) ↔
      T g =ᵐ[volume] fun x => T f (x - fun j => (n j : ℝ)) := by
  refine ⟨wannier_bravais_physical_translation A T hT n f g, ?_⟩
  intro h
  let a : Fin d → ℝ := fun j => (n j : ℝ)
  have hShift : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      T f (x - a) = (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A (x - a)) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (-a)).quasiMeasurePreserving.ae (hT f)
  have hComp : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), g (A x) = f (A (x - a)) := by
    filter_upwards [hT g, h, hShift] with x h₁ h₂ h₃
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (wannier_bravais_covolume_pos A)).ne')
    exact h₁.symm.trans (h₂.trans h₃)
  filter_upwards [bravais_comp_ae A.symm hComp] with x hx
  rw [map_sub, A.apply_symm_apply] at hx
  exact hx

/-- The exact weighted integral after normalized pullback has the physical
density evaluated with the pulled-back position weight. -/
theorem wannier_bravais_weighted_change_variables {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) (w : (Fin d → ℝ) → ℝ≥0∞) :
    (∫⁻ x, w x * ‖T f x‖ₑ^2 ∂volume) =
      ∫⁻ y, w (A.symm y) * ‖f y‖ₑ^2 ∂volume := by
  let C := wannierBravaisCovolume A
  let k := ENNReal.ofReal C
  have hC : 0 < C := wannier_bravais_covolume_pos A
  let g (y : Fin d → ℝ) := w (A.symm y) * ‖f y‖ₑ^2
  have hNorm (z : ℂ) : ‖(Real.sqrt C : ℂ) * z‖ₑ^2 = k * ‖z‖ₑ^2 := by
    have hReal : ‖(Real.sqrt C : ℂ) * z‖^2 = C * ‖z‖^2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hC.le]
    calc
      _ = ENNReal.ofReal (‖(Real.sqrt C : ℂ) * z‖^2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = _ := by rw [hReal, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]
  have hEq : (fun x => w x * ‖T f x‖ₑ^2) =ᵐ[volume] fun x => k * g (A x) := by
    filter_upwards [hT f] with x hx
    rw [hx, hNorm]
    dsimp [g]
    rw [A.symm_apply_apply, mul_left_comm]
  let e := A.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (volume : Measure (Fin d → ℝ))
      (ENNReal.ofReal C⁻¹ • volume) := bravais_measurePreserving A
  have hCV : (∫⁻ x, k * g (e x) ∂volume) =
      ∫⁻ y, k * g y ∂(ENNReal.ofReal C⁻¹ • volume) :=
    he.lintegral_comp_emb e.measurableEmbedding (fun y => k * g y)
  rw [lintegral_congr_ae hEq]
  change (∫⁻ x, k * g (e x) ∂volume) = ∫⁻ y, g y ∂volume
  rw [hCV, lintegral_smul_measure,
    lintegral_const_mul' k g ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hC]
  exact ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hC) ENNReal.ofReal_ne_top

/-- A positive exponential weight is finite for the physical state exactly
when some positive exponential weight is finite for its normalized
Bravais pullback. The exponent may change with the basis. -/
theorem wannier_bravais_physical_exponential_weight {d : ℕ}
    (A : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ))
    (T : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℝ)))
    (hT : ∀ f, T f =ᵐ[volume] fun x => (Real.sqrt (wannierBravaisCovolume A) : ℂ) * f (A x))
    (f : Lp ℂ 2 (volume : Measure (Fin d → ℝ))) :
    (∃ a : ℝ, 0 < a ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (a * wannierPhysicalRadius x)) * ‖f x‖ₑ^2 ∂volume) < ∞) ↔
    (∃ b : ℝ, 0 < b ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (b * wannierPhysicalRadius x)) * ‖T f x‖ₑ^2 ∂volume) < ∞) := by
  let D : ℝ := 1 + (d : ℝ) * ‖A.toContinuousLinearMap‖
  let C : ℝ := 1 + (d : ℝ) * ‖A.symm.toContinuousLinearMap‖
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  constructor
  · rintro ⟨a, ha, h⟩
    let b := a / C
    refine ⟨b, div_pos ha hC, ?_⟩
    rw [wannier_bravais_weighted_change_variables A T hT]
    apply lt_of_le_of_lt (lintegral_mono fun x => ?_) h
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ b * (C * wannierPhysicalRadius x) :=
        mul_le_mul_of_nonneg_left (bravais_radius_le A.symm x) (div_nonneg ha.le hC.le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  · rintro ⟨b, hb, h⟩
    let a := b / D
    refine ⟨a, div_pos hb hD, ?_⟩
    rw [wannier_bravais_weighted_change_variables A T hT] at h
    apply lt_of_le_of_lt (lintegral_mono fun x => ?_) h
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have he := bravais_radius_le A (A.symm x)
    rw [A.apply_symm_apply] at he
    calc
      _ ≤ a * (D * wannierPhysicalRadius (A.symm x)) :=
        mul_le_mul_of_nonneg_left he (div_nonneg hb.le hD.le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']

end Coelestis.SolidElectronic
