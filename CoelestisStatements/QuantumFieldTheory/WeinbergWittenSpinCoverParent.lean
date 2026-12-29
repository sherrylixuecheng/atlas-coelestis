import CoelestisStatements.QuantumFieldTheory.WeinbergWittenWignerPacketCovarianceParent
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

/-- The half-angle lift covers the prescribed axial rotation and
its inverse is the lift at the opposite angle. -/
theorem weinberg_witten_spin_rotation_realizes_axial (θ : ℝ) :
    weinbergWittenSpinLorentz (weinbergWittenSpinRotation θ) = axialPhysicalRotation θ ∧
      (weinbergWittenSpinRotation θ)⁻¹ = weinbergWittenSpinRotation (-θ) := by
  sorry

/-- The half-turn lift projects to the prescribed flip and reverses
the axial rotation at the level of spin matrices. -/
theorem weinberg_witten_spin_flip_conjugates_axial (θ : ℝ) :
    weinbergWittenSpinLorentz weinbergWittenSpinFlip = axialFlip ∧
      weinbergWittenSpinFlip * weinbergWittenSpinRotation θ =
        weinbergWittenSpinRotation (-θ) * weinbergWittenSpinFlip := by
  sorry

/-- The positive-energy axial boost rescales the reference null
vector and commutes with every lifted axial rotation. -/
theorem weinberg_witten_spin_longitudinal_transports_axis (E θ : ℝ) (hE : 0 < E) :
    weinbergWittenSpinLorentz (weinbergWittenSpinLongitudinal E) *ᵥ weinbergWittenAxialMomentum 1 =
      weinbergWittenAxialMomentum E ∧
      weinbergWittenSpinLongitudinal E * weinbergWittenSpinRotation θ =
        weinbergWittenSpinRotation θ * weinbergWittenSpinLongitudinal E := by
  sorry

/-- The transverse laboratory matrix in the spacelike approach
is the projection of an actual spin boost. -/
theorem weinberg_witten_spin_lift_transverse_boost (E v : ℝ)
    (hE : 0 < E) (hv : 0 < v) (hUnit : E ^ 2 + v ^ 2 = 1) :
    ∃ b : SL(2, ℂ), weinbergWittenSpinLorentz b = weinbergWittenTransverseBoost E v := by
  sorry

end Coelestis.QuantumFieldTheory
