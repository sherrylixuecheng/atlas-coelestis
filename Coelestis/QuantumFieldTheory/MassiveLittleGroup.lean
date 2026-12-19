import Physlib.Relativity.SL2C.Cover

/-!
# Little group at a massive rest momentum (QF-68, supporting QF-02)

For a positive mass, fixing the rest four-momentum is equivalent to fixing
the unit time vector. In the restricted Lorentz group this picks out the
rotation subgroup, which Physlib identifies with SO(3). Its preimage under
the spin map is SU(2): the Hermitian matrix representing the unit time
vector is the identity, so its stabilizer consists of unitary spin matrices.
Induced representations and the classification of the other momentum
orbits are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Matrix MatrixGroups Lorentz Lorentz.SL2C

/-- A restricted Lorentz transformation fixes the rest momentum exactly when it is a rotation. -/
theorem massive_rest_stabilizer_iff (m : ℝ) (hm : 0 < m)
    (Λ : LorentzGroup.restricted 3) :
    (Λ.1 • (m • Vector.basis (d := 3) (Sum.inl 0)) = m • Vector.basis (d := 3) (Sum.inl 0)) ↔
      Λ.1 ∈ LorentzGroup.Rotations 3 := by
  rw [Vector.smul_eq_mulVec, Matrix.mulVec_smul, smul_right_inj hm.ne', ← Vector.smul_eq_mulVec]
  change LorentzGroup.toVector Λ.1 = Vector.basis (d := 3) (Sum.inl 0) ↔ _
  rw [LorentzGroup.toVector_eq_basis_iff_timeComponent_eq_one,
    LorentzGroup.mem_rotations_iff]
  exact (and_iff_left Λ.2.1).symm

/-- The spin lifts that fix a positive-mass rest momentum are exactly the SU(2) matrices. -/
theorem massive_rest_spin_stabilizer_iff (m : ℝ) (hm : 0 < m) (A : SL(2, ℂ)) :
    ((toRestrictedLorentzGroup A).1 • (m • Vector.basis (d := 3) (Sum.inl 0)) =
      m • Vector.basis (d := 3) (Sum.inl 0)) ↔
      A.1 ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [Vector.smul_eq_mulVec, Matrix.mulVec_smul, smul_right_inj hm.ne', ← Vector.smul_eq_mulVec]
  change LorentzGroup.toVector (toLorentzGroup A) = Vector.basis (d := 3) (Sum.inl 0) ↔ _
  rw [LorentzGroup.toVector_eq_fun]
  have hPauli :
      (fun i => (toLorentzGroup A).1 i (Sum.inl 0)) = Vector.basis (d := 3) (Sum.inl 0) ↔
        toSelfAdjointMap A (PauliMatrix.pauliBasis' (Sum.inl 0)) =
          PauliMatrix.pauliBasis' (Sum.inl 0) := by
    rw [← PauliMatrix.pauliBasis'.repr.injective.eq_iff]
    rw [funext_iff, Finsupp.ext_iff]
    change (∀ i, (LinearMap.toMatrix PauliMatrix.pauliBasis' PauliMatrix.pauliBasis'
      (toSelfAdjointMap A)) i (Sum.inl 0) = Vector.basis (d := 3) (Sum.inl 0) i) ↔ _
    simp [LinearMap.toMatrix_apply, Vector.basis_apply, eq_comm]
  rw [hPauli, mem_specialUnitaryGroup_iff, and_iff_left (SpecialLinearGroup.det_coe A),
    mem_unitaryGroup_iff]
  constructor <;> intro h
  · simpa [PauliMatrix.pauliBasis', PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix,
      star_eq_conjTranspose] using congrArg Subtype.val h
  · apply Subtype.ext
    simpa [PauliMatrix.pauliBasis', PauliMatrix.pauliSelfAdjoint', PauliMatrix.pauliMatrix,
      star_eq_conjTranspose] using h

end Coelestis.QuantumFieldTheory
