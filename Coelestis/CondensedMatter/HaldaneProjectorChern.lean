import Coelestis.CondensedMatter.HaldaneInteriorChern
import Mathlib.Analysis.Complex.RealDeriv

/-!
# CD-14 · Berry curvature of the differentiated Haldane projector

In the phase-angle convention of `HaldaneInteriorChern`, write the occupied
projector as `(1 - n·σ)/2` for the normalized Bloch texture `n`. Differentiate
the matrix entries along the two real momentum coordinates before taking the
projector commutator. The derivatives are exactly the Pauli tangents in the
existing texture-curvature formula. The gap criterion gives differentiability
of the normalized Haldane texture, so its established flux equals the integral
of this projector curvature. The real-space net flux and Hall conductance are
separate results. Catalogue: CD-14.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.CondensedMatter

/-- The real Berry curvature with momentum derivatives of the actual projector entries. -/
noncomputable def haldaneProjectorBerryCurvature
    (X Y Z : ℝ × ℝ → ℝ) (k : ℝ × ℝ) : ℝ :=
  let P (p : ℝ × ℝ) := haldaneOccupiedProjector (X p) (Y p) (Z p)
  let d₁ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => P (t, k.2) i j) k.1
  let d₂ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => deriv (fun t => P (k.1, t) i j) k.2
  (Complex.I * Matrix.trace (P k * (d₁ * d₂ - d₂ * d₁))).re

private theorem haldane_projector_curve_tangent (X Y Z : ℝ → ℝ) (t dx dy dz : ℝ)
    (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t) (hZ : HasDerivAt Z dz t) :
    (fun i j => deriv (fun s => haldaneOccupiedProjector (X s) (Y s) (Z s) i j) t :
      Matrix (Fin 2) (Fin 2) ℂ) = haldaneProjectorTangent dx dy dz := by
  have hXc := hX.ofReal_comp
  have hYc := hY.ofReal_comp.mul_const Complex.I
  have hZc := hZ.ofReal_comp
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [haldaneOccupiedProjector, haldaneProjectorTangent, haldanePauliMatrix,
      Matrix.one_apply, smul_eq_mul, neg_div, neg_mul] using
      ((hZc.const_sub (1 : ℂ)).const_mul (1 / 2 : ℂ)).deriv
  · have hD : deriv (fun s : ℝ => (Y s : ℂ) * Complex.I - (X s : ℂ)) t =
        (dy : ℂ) * Complex.I - (dx : ℂ) := (hYc.sub hXc).deriv
    simp [haldaneOccupiedProjector, haldaneProjectorTangent, haldanePauliMatrix,
      Matrix.one_apply, smul_eq_mul, neg_div, neg_mul, hD]
    <;> ring
  · have hD : deriv (fun s : ℝ => -((Y s : ℂ) * Complex.I) + -(X s : ℂ)) t =
        -((dy : ℂ) * Complex.I) + -(dx : ℂ) := (hYc.neg.add hXc.neg).deriv
    simp [haldaneOccupiedProjector, haldaneProjectorTangent, haldanePauliMatrix,
      Matrix.one_apply, smul_eq_mul, neg_div, neg_mul, hD]
    <;> ring
  · simpa [haldaneOccupiedProjector, haldaneProjectorTangent, haldanePauliMatrix,
      Matrix.one_apply, smul_eq_mul, neg_div, neg_mul] using
      ((hZc.neg.const_sub (1 : ℂ)).const_mul (1 / 2 : ℂ)).deriv

/-- Matrix-entry derivatives give exactly the Pauli tangents of the texture formula. -/
theorem haldane_projector_berry_eq_texture (X Y Z : ℝ × ℝ → ℝ) (k : ℝ × ℝ)
    (hX : DifferentiableAt ℝ X k) (hY : DifferentiableAt ℝ Y k)
    (hZ : DifferentiableAt ℝ Z k) :
    haldaneProjectorBerryCurvature X Y Z k = haldaneTextureCurvature X Y Z k := by
  obtain ⟨hX₁, hX₂⟩ := haldane_axis_derivative X k hX
  obtain ⟨hY₁, hY₂⟩ := haldane_axis_derivative Y k hY
  obtain ⟨hZ₁, hZ₂⟩ := haldane_axis_derivative Z k hZ
  unfold haldaneProjectorBerryCurvature haldaneTextureCurvature haldaneOccupiedCurvature
  dsimp only
  rw [haldane_projector_curve_tangent _ _ _ _ _ _ _ hX₁ hY₁ hZ₁,
    haldane_projector_curve_tangent _ _ _ _ _ _ _ hX₂ hY₂ hZ₂]

/-- The occupied-projector Chern integral equals the signed valley index at every gapped parameter. -/
theorem haldane_projector_chern_eq_valley_index (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) :
    (1 / (2 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        haldaneProjectorBerryCurvature
          (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
          (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x, y)) =
      haldaneNorthValleyIndex m c := by
  let X (k : ℝ × ℝ) := haldaneAngleX k / haldaneAngleRadius m c k
  let Y (k : ℝ × ℝ) := haldaneAngleY k / haldaneAngleRadius m c k
  let Z (k : ℝ × ℝ) := haldaneAngleZ m c k / haldaneAngleRadius m c k
  change (1 / (2 * Real.pi)) *
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneProjectorBerryCurvature X Y Z (x, y)) = _
  have hSq (k : ℝ × ℝ) :
      0 < haldaneAngleX k ^ 2 + haldaneAngleY k ^ 2 + haldaneAngleZ m c k ^ 2 := by
    by_contra! hNonpos
    have hX : haldaneAngleX k = 0 := by
      by_contra hNe
      nlinarith only [hNonpos, sq_pos_of_ne_zero hNe, sq_nonneg (haldaneAngleY k),
        sq_nonneg (haldaneAngleZ m c k)]
    have hY : haldaneAngleY k = 0 := by
      by_contra hNe
      nlinarith only [hNonpos, sq_nonneg (haldaneAngleX k), sq_pos_of_ne_zero hNe,
        sq_nonneg (haldaneAngleZ m c k)]
    have hZ : haldaneAngleZ m c k = 0 := by
      by_contra hNe
      nlinarith only [hNonpos, sq_nonneg (haldaneAngleX k), sq_nonneg (haldaneAngleY k),
        sq_pos_of_ne_zero hNe]
    apply hgap
    exact (haldane_gap_closes_iff m c).mp
      ⟨Real.cos k.1, Real.sin k.1, Real.cos k.2, Real.sin k.2,
        by linarith [Real.sin_sq_add_cos_sq k.1], by linarith [Real.sin_sq_add_cos_sq k.2],
        hX, hY, hZ⟩
  have hCX : ContDiff ℝ 1 haldaneAngleX := by unfold haldaneAngleX; fun_prop
  have hCY : ContDiff ℝ 1 haldaneAngleY := by unfold haldaneAngleY; fun_prop
  have hCZ : ContDiff ℝ 1 (haldaneAngleZ m c) := by
    unfold haldaneAngleZ haldaneMass
    fun_prop
  have hCR : ContDiff ℝ 1 (haldaneAngleRadius m c) :=
    (((hCX.pow 2).add (hCY.pow 2)).add (hCZ.pow 2)).sqrt (fun k => (hSq k).ne')
  have hR (k : ℝ × ℝ) : haldaneAngleRadius m c k ≠ 0 := (Real.sqrt_pos.mpr (hSq k)).ne'
  have hDX : Differentiable ℝ X := (hCX.div hCR hR).differentiable (by norm_num)
  have hDY : Differentiable ℝ Y := (hCY.div hCR hR).differentiable (by norm_num)
  have hDZ : Differentiable ℝ Z := (hCZ.div hCR hR).differentiable (by norm_num)
  have hIntegral :
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        haldaneProjectorBerryCurvature X Y Z (x, y)) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        haldaneTextureCurvature X Y Z (x, y)) := by
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro y _
    exact haldane_projector_berry_eq_texture X Y Z (x, y) (hDX _) (hDY _) (hDZ _)
  rw [hIntegral]
  exact haldane_chern_eq_valley_index m c hgap

end Coelestis.CondensedMatter
