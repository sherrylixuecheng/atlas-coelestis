import Coelestis.SpecialRelativity.SpinLorentzContinuity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The spin covering of the restricted Lorentz group has no continuous section (SR-14)

`SL(2,ℂ) → SO⁺(1,3)` is surjective with kernel `{1, -1}`. A Lorentz transformation cannot be given
a spin matrix continuously on the whole group: along the rotations by `θ ∈ [0, 2π]` about the
third axis the lift `diag (e^{iθ/2}, e^{-iθ/2})` changes sign.

Setting: continuity of a section is continuity of its four complex matrix entries; the restricted
group carries its subspace topology. Proof sketch: a section `s` composed with the path equals
`±` the lift. The sign is a continuous function of `θ` with values `±1` and opposite values at
`0` and `2π`.
Not covered: the covering-map property and simple connectivity of `SL(2,ℂ)`, which are proved on
paper in the accompanying note.
Catalogue id: SR-14. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C

noncomputable section

/-- The spin lift of the rotation by `θ` about the third axis. -/
def axialSpinRotation (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I), 0;
      0, Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))], by
    rw [Matrix.det_fin_two_of, ← Complex.exp_add]
    simp⟩

/-- The rotation path in the restricted Lorentz group is continuous. -/
theorem axialRotation_continuous :
    Continuous fun θ : ℝ => toRestrictedLorentzGroup (axialSpinRotation θ) := by
  have hAngle : Continuous fun θ : ℝ => ((θ / 2 : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const
  have hMatrix : Continuous fun θ : ℝ => (axialSpinRotation θ).1 := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_exp.comp hAngle
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_exp.comp hAngle.neg
  letI : TopologicalSpace SL(2, ℂ) :=
    TopologicalSpace.induced (fun M : SL(2, ℂ) => M.1) inferInstance
  exact spin_lorentz_map_continuous.comp (continuous_induced_rng.mpr hMatrix)

/-- Two spin matrices with the same Lorentz image agree up to sign. -/
theorem spin_eq_or_eq_neg_of_same_image {M N : SL(2, ℂ)}
    (hImage : toRestrictedLorentzGroup M = toRestrictedLorentzGroup N) :
    M.1 = N.1 ∨ M.1 = -N.1 := by
  have hKernel : toLorentzGroup (M * N⁻¹) = 1 := by
    have h : toLorentzGroup M = toLorentzGroup N := congrArg Subtype.val hImage
    rw [map_mul, map_inv, h, mul_inv_cancel]
  have hProduct : (M * N⁻¹).1 * N.1 = M.1 := by
    have h : M * N⁻¹ * N = M := inv_mul_cancel_right M N
    exact congrArg Subtype.val h
  rcases (toLorentzGroup_eq_one_iff _).mp hKernel with h | h
  · left
    rw [← hProduct, h, Matrix.one_mul]
  · right
    rw [← hProduct, h, Matrix.neg_mul, Matrix.one_mul]

/-- The full turn has the same Lorentz image as the identity. -/
theorem axialRotation_full_turn :
    toRestrictedLorentzGroup (axialSpinRotation (2 * Real.pi)) =
      toRestrictedLorentzGroup (axialSpinRotation 0) := by
  have hNeg : (axialSpinRotation (2 * Real.pi)).1 = -1 := by
    have hAngle : ((2 * Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axialSpinRotation, hAngle, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hOne : (axialSpinRotation 0).1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axialSpinRotation]
  apply Subtype.ext
  exact ((toLorentzGroup_eq_one_iff _).mpr (Or.inr hNeg)).trans
    ((toLorentzGroup_eq_one_iff _).mpr (Or.inl hOne)).symm

/-- There is no continuous choice of spin matrix on the restricted Lorentz group. -/
theorem no_continuous_spin_section :
    ¬ ∃ s : LorentzGroup.restricted 3 → SL(2, ℂ),
      Continuous (fun Λ => (s Λ).1) ∧ ∀ Λ, toRestrictedLorentzGroup (s Λ) = Λ := by
  rintro ⟨s, hCont, hSection⟩
  let σ : ℝ → ℝ := fun θ =>
    ((s (toRestrictedLorentzGroup (axialSpinRotation θ))).1 0 0 *
      Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))).re
  have hAngle : Continuous fun θ : ℝ => -(((θ / 2 : ℝ) : ℂ) * Complex.I) :=
    ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const).neg
  have hσ : Continuous σ := by
    have hPath := hCont.comp axialRotation_continuous
    have hEntry : Continuous fun θ : ℝ =>
        (s (toRestrictedLorentzGroup (axialSpinRotation θ))).1 0 0 :=
      (continuous_apply 0).comp ((continuous_apply 0).comp hPath)
    exact Complex.continuous_re.comp (hEntry.mul (Complex.continuous_exp.comp hAngle))
  have hSign (θ : ℝ) : σ θ = 1 ∨ σ θ = -1 := by
    have hPhase : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hEntry : (axialSpinRotation θ).1 0 0 = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := rfl
    rcases spin_eq_or_eq_neg_of_same_image (hSection _) with h | h
    · left
      change ((s (toRestrictedLorentzGroup (axialSpinRotation θ))).1 0 0 * _).re = 1
      rw [h, hEntry, hPhase, Complex.one_re]
    · right
      change ((s (toRestrictedLorentzGroup (axialSpinRotation θ))).1 0 0 * _).re = -1
      rw [h, Matrix.neg_apply, hEntry, neg_mul, hPhase, Complex.neg_re, Complex.one_re]
  have hFlip : σ (2 * Real.pi) = -σ 0 := by
    have hEnd : Complex.exp (-(((2 * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -1 := by
      rw [show ((2 * Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
        push_cast
        ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hStart : Complex.exp (-(((0 / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by simp
    change (_ * Complex.exp (-(((2 * Real.pi / 2 : ℝ) : ℂ) * Complex.I))).re =
      -(_ * Complex.exp (-(((0 / 2 : ℝ) : ℂ) * Complex.I))).re
    rw [axialRotation_full_turn, hEnd, hStart, mul_neg, mul_one, Complex.neg_re]
  have hZero : ∃ θ, σ θ = 0 := by
    rcases hSign 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hσ
        ⟨2 * Real.pi, by rw [hFlip, h]; norm_num⟩ ⟨0, by rw [h]; norm_num⟩
    · exact mem_range_of_exists_le_of_exists_ge hσ
        ⟨0, by rw [h]; norm_num⟩ ⟨2 * Real.pi, by rw [hFlip, h]; norm_num⟩
  obtain ⟨θ, hθ⟩ := hZero
  rcases hSign θ with h | h <;> rw [hθ] at h <;> norm_num at h

end

end Coelestis.SpecialRelativity
