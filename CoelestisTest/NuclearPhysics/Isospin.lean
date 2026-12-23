import Coelestis.NuclearPhysics.Isospin

/-!
# Tests for NP-03 · Isospin SU(2) of the nucleon doublet

1. **The hypotheses can hold together**: `B = 1` for the charge theorem, and the non-identity
   isospin rotation `U = diag(i, -i)` (a rotation by `π` about the `T₃` axis) lies in `SU(2)`, so
   `isospin_commutator_conj` applies to it.
2. **Known answers for the Levi-Civita symbol**: `ε₀₁₂ = 1`, `ε₁₀₂ = -1`, `ε₂₀₁ = 1`, `ε₀₀₁ = 0`.
3. **Known answers for the generators**: `T₃ = diag(½, -½)`, and `[T₁, T₂] = i T₃` in the
   physicists' indexing (`Fin 3` indices `0, 1, 2`).
4. **Known answer for the charge operator**: with `B = 1`, `Q = diag(1, 0)`.
-/

namespace Coelestis.NuclearPhysics.Test

open Matrix Complex

/-- An isospin rotation by `π` about the third axis: `diag(i, -i)`. -/
private def rotZ : Matrix (Fin 2) (Fin 2) ℂ := !![I, 0; 0, -I]

/-- Test 1: `diag(i, -i)` is in `SU(2)`. -/
private theorem rotZ_mem : rotZ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  refine ⟨?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · simp [rotZ, Matrix.det_fin_two]

/-- Test 1: `rotZ` is not the identity, so the witness is a genuine rotation. -/
private theorem rotZ_ne_one : rotZ ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hre := congrArg Complex.re h00
  simp [rotZ] at hre

/-- Test 1: the covariance theorem applies to `rotZ`. -/
example (i j : Fin 3) :
    (rotZ * isospinOp i * star rotZ) * (rotZ * isospinOp j * star rotZ) -
        (rotZ * isospinOp j * star rotZ) * (rotZ * isospinOp i * star rotZ) =
      I • ∑ k, isospinEpsilon i j k • (rotZ * isospinOp k * star rotZ) :=
  isospin_commutator_conj rotZ rotZ_mem i j

/-- Test 1: the charge theorem applies with `B = 1`. -/
example : nucleonCharge 1 *ᵥ protonState = (1 : ℂ) • protonState ∧
    nucleonCharge 1 *ᵥ neutronState = (0 : ℂ) • neutronState :=
  nucleonCharge_proton_neutron 1 rfl

/-- Test 2: Levi-Civita values. -/
private theorem isospinEpsilon_values :
    isospinEpsilon 0 1 2 = 1 ∧ isospinEpsilon 1 0 2 = -1 ∧ isospinEpsilon 2 0 1 = 1 ∧
      isospinEpsilon 0 0 1 = 0 := by
  norm_num [isospinEpsilon]

/-- Test 3: `T₃ = diag(½, -½)`. -/
private theorem isospinOp_two_eq : isospinOp 2 = !![(1 / 2 : ℂ), 0; 0, -1 / 2] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [isospinOp, pauli]
  ring

/-- Test 3: `[T₁, T₂] = i T₃`. -/
private theorem isospin_commutator_zero_one :
    isospinOp 0 * isospinOp 1 - isospinOp 1 * isospinOp 0 = I • isospinOp 2 := by
  rw [isospin_commutator]
  simp [Fin.sum_univ_three, isospinEpsilon]

/-- Test 4: with `B = 1`, the charge operator is `diag(1, 0)`. -/
private theorem nucleonCharge_one_eq : nucleonCharge 1 = !![(1 : ℂ), 0; 0, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [nucleonCharge, isospinOp, pauli]
  norm_num

end Coelestis.NuclearPhysics.Test
