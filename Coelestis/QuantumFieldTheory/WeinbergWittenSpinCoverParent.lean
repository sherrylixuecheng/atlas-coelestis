import Coelestis.QuantumFieldTheory.WeinbergWittenWignerPacketCovarianceParent
import Physlib.Relativity.SL2C.CayleyKlein
import Physlib.Relativity.LorentzGroup.Boosts.Axis
import PhyslibAlpha.Relativity.SL2C.AxisRotations

/-!
# QF-22 · Explicit axial lifts in the Lorentz spin cover

Physlib's covering map uses coordinates (t,x,y,z). Reordering them
to (t,z,x,y) identifies its image with the matrices of the spacelike
Weinberg–Witten argument. Axial rotations use the half-angle lift.
The half turn about x reverses that rotation already in SL(2,ℂ).
The diagonal z boost commutes with the axial lift and rescales the
positive axial null vector. A transverse x boost realizes the
laboratory boost used in the punctured forward approach.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups
open scoped ComplexConjugate BigOperators

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)
local notation "PhysIndex" => (Fin 1 ⊕ Fin 3)

/-- Identify Atlas (t,z,x,y) coordinates with the Physlib Pauli order. -/
def weinbergWittenSpinIndices : Fin 4 ≃ (Fin 1 ⊕ Fin 3) where
  toFun := ![Sum.inl 0, Sum.inr 2, Sum.inr 0, Sum.inr 1]
  invFun := Sum.elim (fun _ => 0) ![2, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases i with i | i <;> fin_cases i <;> rfl

/-- Physlib's spin covering map in the Atlas four-vector order. -/
noncomputable def weinbergWittenSpinLorentz : Spin →* Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.reindexRingEquiv ℂ weinbergWittenSpinIndices.symm).toMonoidHom.comp
    (LorentzGroup.toComplex.comp Lorentz.SL2C.toLorentzGroup)

/-- The phase in the upper entry of the diagonal half-angle lift. -/
noncomputable def weinbergWittenSpinHalfAngle (θ : ℝ) : ℂ :=
  Complex.exp (((-θ / 2 : ℝ) : ℂ) * Complex.I)

/-- The lifted rotation around the positive axial direction. -/
noncomputable def weinbergWittenSpinRotation (θ : ℝ) : Spin :=
  Lorentz.SL2C.cayleyKlein (weinbergWittenSpinHalfAngle θ) 0 (by
    simp [weinbergWittenSpinHalfAngle, Complex.normSq_eq_norm_sq, Complex.norm_exp,
      Complex.mul_re])

/-- The chosen half-turn lift around x. Its image reverses z. -/
noncomputable def weinbergWittenSpinFlip : Spin := Lorentz.SL2C.halfTurn 0

/-- The axial spin boost taking unit energy to E for E > 0. -/
noncomputable def weinbergWittenSpinLongitudinal (E : ℝ) : Spin :=
  if hE : 0 < E then
    Lorentz.SL2C.boostAxis 2 (Real.sqrt E)⁻¹ (inv_ne_zero (Real.sqrt_pos.mpr hE).ne')
  else 1

private theorem spinLorentz_apply (M : Spin) (i j : Fin 4) :
    weinbergWittenSpinLorentz M i j =
      (((Lorentz.SL2C.toLorentzGroup M).1
        (weinbergWittenSpinIndices i) (weinbergWittenSpinIndices j) : ℝ) : ℂ) := rfl

private theorem spinLorentz_axis_apply (k : Fin 3) (t : ℝ) (ht : t ≠ 0) (i j : Fin 4) :
    weinbergWittenSpinLorentz (Lorentz.SL2C.boostAxis k t ht) i j =
      (((LorentzGroup.boostAxis k t ht).1
        (weinbergWittenSpinIndices i) (weinbergWittenSpinIndices j) : ℝ) : ℂ) := rfl

private theorem halfAngle_normSq (θ : ℝ) :
    Complex.normSq (weinbergWittenSpinHalfAngle θ) = 1 := by
  simp [weinbergWittenSpinHalfAngle, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.mul_re]

private theorem halfAngle_neg (θ : ℝ) :
    weinbergWittenSpinHalfAngle (-θ) = conj (weinbergWittenSpinHalfAngle θ) := by
  unfold weinbergWittenSpinHalfAngle
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_neg]
  push_cast
  congr 1
  ring

private theorem halfAngle_sq (θ : ℝ) :
    weinbergWittenSpinHalfAngle θ ^ 2 = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  rw [pow_two, weinbergWittenSpinHalfAngle, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem spinRotation_val (θ : ℝ) :
    (weinbergWittenSpinRotation θ).1 =
      !![weinbergWittenSpinHalfAngle θ, 0; 0, conj (weinbergWittenSpinHalfAngle θ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weinbergWittenSpinRotation, Lorentz.SL2C.cayleyKlein]

private theorem timeColumn_rotation (L : LorentzGroup.Rotations 3) (i : PhysIndex) :
    L.1.1 i (Sum.inl 0) = if i = Sum.inl 0 then 1 else 0 := by
  have h := congrArg (fun v : Lorentz.Vector 3 => v i) (LorentzGroup.toVector_rotation L)
  by_cases hi : i = Sum.inl 0
  · subst i
    simpa only [LorentzGroup.toVector_apply, Lorentz.Vector.basis_apply, if_pos rfl] using h
  · simpa only [LorentzGroup.toVector_apply, Lorentz.Vector.basis_apply, if_neg hi,
      if_neg (Ne.symm hi)] using h

private theorem timeRow_rotation (L : LorentzGroup.Rotations 3) (j : PhysIndex) :
    L.1.1 (Sum.inl 0) j = if j = Sum.inl 0 then 1 else 0 := by
  have hT : LorentzGroup.transpose L.1 ∈ LorentzGroup.Rotations 3 :=
    (LorentzGroup.transpose_mem_rotations L.1).2 L.property
  simpa [LorentzGroup.transpose_val] using timeColumn_rotation ⟨LorentzGroup.transpose L.1, hT⟩ j

private theorem spinRotation_spatial (θ : ℝ) (i j : Fin 3) :
    (Lorentz.SL2C.toLorentzGroup (weinbergWittenSpinRotation θ)).1 (Sum.inr i) (Sum.inr j) =
      !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] i j := by
  have h := Lorentz.SL2C.cayleyKleinRotation_inr_inr (weinbergWittenSpinHalfAngle θ) 0
    (by simp [halfAngle_normSq]) i j
  change (Lorentz.SL2C.toLorentzGroup (weinbergWittenSpinRotation θ)).1
    (Sum.inr i) (Sum.inr j) = _ at h
  rw [h]
  simp only [halfAngle_sq, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, add_zero, map_zero, mul_zero,
    Complex.zero_re, Complex.zero_im, neg_zero, halfAngle_normSq, Complex.normSq_zero]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- The half-angle lift covers the prescribed axial rotation and
its inverse is the lift at the opposite angle. -/
theorem weinberg_witten_spin_rotation_realizes_axial (θ : ℝ) :
    weinbergWittenSpinLorentz (weinbergWittenSpinRotation θ) = axialPhysicalRotation θ ∧
      (weinbergWittenSpinRotation θ)⁻¹ = weinbergWittenSpinRotation (-θ) := by
  constructor
  · let L := Lorentz.SL2C.cayleyKleinRotation (weinbergWittenSpinHalfAngle θ) 0
      (by simp [halfAngle_normSq])
    have hCol (i : PhysIndex) :
        (Lorentz.SL2C.toLorentzGroup (weinbergWittenSpinRotation θ)).1 i (Sum.inl 0) =
          if i = Sum.inl 0 then 1 else 0 := timeColumn_rotation L i
    have hRow (j : PhysIndex) :
        (Lorentz.SL2C.toLorentzGroup (weinbergWittenSpinRotation θ)).1 (Sum.inl 0) j =
          if j = Sum.inl 0 then 1 else 0 := timeRow_rotation L j
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinLorentz_apply, weinbergWittenSpinIndices, hCol, hRow, spinRotation_spatial,
        axialPhysicalRotation]
  · apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (weinbergWittenSpinRotation θ).1 * (weinbergWittenSpinRotation (-θ)).1 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ)
    have hProd : weinbergWittenSpinHalfAngle θ * conj (weinbergWittenSpinHalfAngle θ) = 1 := by
      rw [Complex.mul_conj, halfAngle_normSq]
      norm_num
    have hProd' : conj (weinbergWittenSpinHalfAngle θ) * weinbergWittenSpinHalfAngle θ = 1 :=
      (mul_comm _ _).trans hProd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinRotation_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply, halfAngle_neg, hProd, hProd']

/-- The half-turn lift projects to the prescribed flip and reverses
the axial rotation at the level of spin matrices. -/
theorem weinberg_witten_spin_flip_conjugates_axial (θ : ℝ) :
    weinbergWittenSpinLorentz weinbergWittenSpinFlip = axialFlip ∧
      weinbergWittenSpinFlip * weinbergWittenSpinRotation θ =
        weinbergWittenSpinRotation (-θ) * weinbergWittenSpinFlip := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [spinLorentz_apply, weinbergWittenSpinFlip, weinbergWittenSpinIndices,
        Lorentz.SL2C.toLorentzGroup_halfTurn_apply, Lorentz.halfTurnSign, axialFlip]
  · apply Subtype.ext
    change weinbergWittenSpinFlip.1 * (weinbergWittenSpinRotation θ).1 =
      (weinbergWittenSpinRotation (-θ)).1 * weinbergWittenSpinFlip.1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weinbergWittenSpinFlip, spinRotation_val,
        Matrix.mul_apply, Fin.sum_univ_two, halfAngle_neg, mul_comm]

/-- The positive-energy axial boost rescales the reference null
vector and commutes with every lifted axial rotation. -/
theorem weinberg_witten_spin_longitudinal_transports_axis (E θ : ℝ) (hE : 0 < E) :
    weinbergWittenSpinLorentz (weinbergWittenSpinLongitudinal E) *ᵥ weinbergWittenAxialMomentum 1 =
      weinbergWittenAxialMomentum E ∧
      weinbergWittenSpinLongitudinal E * weinbergWittenSpinRotation θ =
        weinbergWittenSpinRotation θ * weinbergWittenSpinLongitudinal E := by
  let t := (Real.sqrt E)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hE).ne'
  have hLift : weinbergWittenSpinLongitudinal E = Lorentz.SL2C.boostAxis 2 t ht := by
    simp [weinbergWittenSpinLongitudinal, hE, t]
  constructor
  · have htInv : t⁻¹ ^ 2 = E := by simp [t, Real.sq_sqrt hE.le]
    have hTime : (t ^ 2 + t⁻¹ ^ 2) / 2 - (t ^ 2 - t⁻¹ ^ 2) / 2 = E := by
      rw [← htInv]
      ring
    have hTime' : (t ^ 2 + (t ^ 2)⁻¹) / 2 + -((t ^ 2 - (t ^ 2)⁻¹) / 2) = E := by
      simpa only [← inv_pow, sub_eq_add_neg] using hTime
    have hTimeC := congrArg (fun x : ℝ => (x : ℂ)) hTime'
    push_cast at hTimeC
    rw [hLift]
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, weinbergWittenAxialMomentum,
        spinLorentz_axis_apply, weinbergWittenSpinIndices, LorentzGroup.boostAxis_apply] <;>
      push_cast <;>
      first | exact hTimeC | simpa only [add_comm] using hTimeC
  · rw [hLift]
    apply Subtype.ext
    change (Lorentz.SL2C.boostAxis 2 t ht).1 * (weinbergWittenSpinRotation θ).1 =
      (weinbergWittenSpinRotation θ).1 * (Lorentz.SL2C.boostAxis 2 t ht).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinRotation_val,
        Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The transverse laboratory matrix in the spacelike approach
is the projection of an actual spin boost. -/
theorem weinberg_witten_spin_lift_transverse_boost (E v : ℝ)
    (hE : 0 < E) (hv : 0 < v) (hUnit : E ^ 2 + v ^ 2 = 1) :
    ∃ b : SL(2, ℂ), weinbergWittenSpinLorentz b = weinbergWittenTransverseBoost E v := by
  have hvOne : v < 1 := by nlinarith
  let t := Real.sqrt ((1 - v) / E)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hvOne) hE)
  have htSq : t ^ 2 = (1 - v) / E :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hvOne.le) hE.le)
  have htInvSq : t⁻¹ ^ 2 = (1 + v) / E := by
    rw [inv_pow, htSq]
    field_simp [hE.ne', (sub_pos.mpr hvOne).ne']
    nlinarith
  have hDiag : (t ^ 2 + t⁻¹ ^ 2) / 2 = E⁻¹ := by
    rw [htSq, htInvSq]
    field_simp [hE.ne']
    ring
  have hCross : -((t ^ 2 - t⁻¹ ^ 2) / 2) = E⁻¹ * v := by
    rw [htSq, htInvSq]
    field_simp [hE.ne']
    ring
  rw [inv_pow] at hDiag hCross
  have hDiagC := congrArg (fun x : ℝ => (x : ℂ)) hDiag
  have hCrossC := congrArg (fun x : ℝ => (x : ℂ)) hCross
  push_cast at hDiagC hCrossC
  refine ⟨Lorentz.SL2C.boostAxis 0 t ht0.ne', ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinLorentz_axis_apply, weinbergWittenSpinIndices, LorentzGroup.boostAxis_apply,
      weinbergWittenTransverseBoost, Complex.ofReal_inv, Complex.ofReal_mul] <;>
    push_cast <;> first | exact hDiagC | exact hCrossC

end Coelestis.QuantumFieldTheory
