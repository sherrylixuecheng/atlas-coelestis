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
Catalogue id: SR-14. Proof author: GPT-6.2 Sol medium.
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

set_option maxHeartbeats 2000000 in
/-- The rotation path in the restricted Lorentz group is continuous. -/
theorem axialRotation_continuous :
    Continuous fun θ : ℝ => toRestrictedLorentzGroup (axialSpinRotation θ) := by
  letI : TopologicalSpace SL(2, ℂ) :=
    TopologicalSpace.induced (fun M : SL(2, ℂ) => M.1) inferInstance
  have hLift : Continuous axialSpinRotation := by
    apply continuous_induced_rng.mpr
    change Continuous (fun θ => (axialSpinRotation θ).1)
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · change Continuous (fun θ : ℝ => Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I))
      fun_prop
    · exact continuous_const
    · exact continuous_const
    · change Continuous (fun θ : ℝ => Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)))
      fun_prop
  exact spin_lorentz_map_continuous.comp hLift

/-- Two spin matrices with the same Lorentz image agree up to sign. -/
theorem spin_eq_or_eq_neg_of_same_image {M N : SL(2, ℂ)}
    (hImage : toRestrictedLorentzGroup M = toRestrictedLorentzGroup N) :
    M.1 = N.1 ∨ M.1 = -N.1 := by
  have hImage' : toLorentzGroup M = toLorentzGroup N := congrArg Subtype.val hImage
  have hKernel : toLorentzGroup (M * N⁻¹) = 1 := by
    simp [hImage']
  have hProduct : ((M * N⁻¹).1 : Matrix (Fin 2) (Fin 2) ℂ) * N.1 = M.1 :=
    congrArg Subtype.val (inv_mul_cancel_right M N)
  rcases (toLorentzGroup_eq_one_iff _).mp hKernel with hPlus | hMinus
  · left
    simpa only [hPlus, Matrix.one_mul] using hProduct.symm
  · right
    simpa only [hMinus, Matrix.neg_mul, Matrix.one_mul] using hProduct.symm

/-- The full turn has the same Lorentz image as the identity. -/
theorem axialRotation_full_turn :
    toRestrictedLorentzGroup (axialSpinRotation (2 * Real.pi)) =
      toRestrictedLorentzGroup (axialSpinRotation 0) := by
  have hZero : (axialSpinRotation 0).1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [axialSpinRotation, Matrix.one_apply]
  have hTurn : (axialSpinRotation (2 * Real.pi)).1 = -1 := by
    have hHalf : (2 * Real.pi) / 2 = Real.pi := by ring
    have hExpNegative : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axialSpinRotation, hHalf, Matrix.one_apply, Complex.exp_pi_mul_I, hExpNegative]
  apply Subtype.ext
  exact ((toLorentzGroup_eq_one_iff _).mpr (Or.inr hTurn)).trans
    (((toLorentzGroup_eq_one_iff _).mpr (Or.inl hZero)).symm)

/-- There is no continuous choice of spin matrix on the restricted Lorentz group. -/
theorem no_continuous_spin_section :
    ¬ ∃ s : LorentzGroup.restricted 3 → SL(2, ℂ),
      Continuous (fun Λ => (s Λ).1) ∧ ∀ Λ, toRestrictedLorentzGroup (s Λ) = Λ := by
  rintro ⟨s, hCont, hSection⟩
  let liftValue (θ : ℝ) := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  let picked (θ : ℝ) := (s (toRestrictedLorentzGroup (axialSpinRotation θ))).1 0 0
  let sign (θ : ℝ) := (picked θ / liftValue θ).re
  have hLift : Continuous liftValue := by unfold liftValue; fun_prop
  have hPick : Continuous picked := by
    unfold picked
    exact ((hCont.comp axialRotation_continuous).matrix_elem 0 0)
  have hSign : Continuous sign :=
    Complex.continuous_re.comp (hPick.div hLift (fun _ => Complex.exp_ne_zero _))
  have hLiftNonzero (θ : ℝ) : liftValue θ ≠ 0 := Complex.exp_ne_zero _
  have hValues (θ : ℝ) : sign θ = 1 ∨ sign θ = -1 := by
    rcases spin_eq_or_eq_neg_of_same_image (hSection (toRestrictedLorentzGroup (axialSpinRotation θ))) with h | h
    · left
      have hEntry : picked θ = liftValue θ :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
      simp [sign, hEntry, div_self (hLiftNonzero θ)]
    · right
      have hEntry : picked θ = -liftValue θ :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
      simp [sign, hEntry, neg_div, div_self (hLiftNonzero θ)]
  have hPickSame : picked (2 * Real.pi) = picked 0 := by
    unfold picked
    rw [axialRotation_full_turn]
  have hEndpoints : sign (2 * Real.pi) = -sign 0 := by
    have hHalf : (2 * Real.pi) / 2 = Real.pi := by ring
    simp [sign, hPickSame, liftValue, hHalf, Complex.exp_pi_mul_I, div_neg_eq_neg_div]
  have hNoZero (θ : ℝ) : sign θ ≠ 0 := by
    intro h
    have := hValues θ
    norm_num [h] at this
  rcases hValues 0 with h | h
  · obtain ⟨θ, hθ⟩ := intermediate_value_univ (2 * Real.pi) 0 hSign
      (show 0 ∈ Set.Icc (sign (2 * Real.pi)) (sign 0) by rw [hEndpoints, h]; norm_num)
    exact hNoZero θ hθ
  · obtain ⟨θ, hθ⟩ := intermediate_value_univ 0 (2 * Real.pi) hSign
      (show 0 ∈ Set.Icc (sign 0) (sign (2 * Real.pi)) by rw [hEndpoints, h]; norm_num)
    exact hNoZero θ hθ

end

end Coelestis.SpecialRelativity
