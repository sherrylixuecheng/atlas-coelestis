import Coelestis.QuantumFoundations.Virial
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for QM-05 · Quantum virial theorem

The tests use the one-dimensional Hilbert space `ℂ`, where an operator is multiplication by a number.

1. **The hypotheses can hold together** (the statements are not vacuous): a toy "Coulomb" system with
   `T = 1`, `V = −2`, so `H = T + V = −1`, `ψ = 1`, energy `E = −1`, `D = 0` and `W = (−1)·V`
   satisfies every hypothesis of `virial_coulomb` (and of the general theorems with `k = −1`);
   a toy "harmonic" system with `T = V = 1`, `W = 2·V`, energy `2` satisfies those of
   `virial_harmonic`.
2. **Known answer**: for the Coulomb toy, `⟨T⟩ = 1 = −E` and `E = (1 + k/2)⟨V⟩ = ½·(−2) = −1`,
   computed directly and recovered from the theorems.
-/

namespace Coelestis.QuantumFoundations.Test

/-- Operators on the one-dimensional Hilbert space `ℂ`. -/
private abbrev Op := ℂ →L[ℂ] ℂ

/-- The toy Coulomb Hamiltonian `1 + (−2) = −1` is self-adjoint. -/
private theorem coulomb_selfAdjoint : IsSelfAdjoint ((1 : Op) + -2) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; simp [map_ofNat]; ring

/-- The commutator hypothesis holds with `D = 0`, `W = (−1)·V`, `ħ = 1`: both sides vanish. -/
private theorem coulomb_comm : ⁅(1 : Op) + -2, (0 : Op)⁆ =
    (((1 : ℝ) : ℂ) * Complex.I) • ((-1 : ℂ) • (-2 : Op) - 2 • (1 : Op)) := by
  rw [Ring.lie_def]; simp

/-- `ψ = 1` is an eigenvector of the toy Coulomb Hamiltonian with energy `−1`. -/
private theorem coulomb_eig : ((1 : Op) + -2) (1 : ℂ) = ((-1 : ℝ) : ℂ) • (1 : ℂ) := by
  simp; norm_num

/-- Test 1a: all hypotheses of `virial_coulomb` hold together, and its conclusion follows. -/
example : inner ℂ (1 : ℂ) ((1 : Op) 1) = -(((-1 : ℝ)) : ℂ) :=
  virial_coulomb (1 : Op) (-2) 0 ((-1 : ℂ) • (-2 : Op)) coulomb_selfAdjoint 1 one_ne_zero
    coulomb_comm rfl 1 (by simp) (-1) coulomb_eig

/-- Test 1b: the hypotheses of the general theorems with `k = −1` hold, giving `E = (1 + k/2)⟨V⟩`. -/
example : ((-1 : ℝ) : ℂ) = (1 + ((-1 : ℝ) : ℂ) / 2) * inner ℂ (1 : ℂ) ((-2 : Op) 1) :=
  virial_energy_potential (1 : Op) (-2) 0 ((-1 : ℂ) • (-2 : Op)) coulomb_selfAdjoint 1 one_ne_zero
    coulomb_comm (-1) (by norm_num) 1 (by simp) (-1) coulomb_eig

/-- Test 1c: the toy harmonic system `T = V = 1`, `W = 2·V`, energy `2` satisfies the hypotheses of
`virial_harmonic`. -/
example : inner ℂ (1 : ℂ) ((1 : Op) 1) = inner ℂ (1 : ℂ) ((1 : Op) 1) :=
  virial_harmonic (1 : Op) 1 0 ((2 : ℂ) • (1 : Op))
    (by rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y; simp; ring)
    1 one_ne_zero (by rw [Ring.lie_def]; ext; simp) rfl 1 2 (by simp; norm_num)

/-- Test 2a (known answer, direct): in the Coulomb toy `⟨T⟩ = 1`, which is `−E` for `E = −1`. -/
example : inner ℂ (1 : ℂ) ((1 : Op) 1) = 1 := by simp

/-- Test 2b (known answer, direct): `⟨V⟩ = −2`, and `(1 + k/2)⟨V⟩ = ½ · (−2) = −1 = E`. -/
example : (1 + ((-1 : ℝ) : ℂ) / 2) * inner ℂ (1 : ℂ) ((-2 : Op) 1) = -1 := by
  simp; norm_num

/-! ### A two-level example with a non-zero commutator

On `ℂ²` take `T = (σ_z − σ_x)/3`, `V = (2σ_z + σ_x)/3` (so `H = T + V = σ_z`), `W = 1·V` (`k = 1`),
`D = −σ_y/2` and `ħ = 1`. Then `[H, D] = i σ_x = i (W − 2T) ≠ 0`, so the commutator hypothesis
does real work. In the eigenstate `e₀` (energy `1`), `⟨T⟩ = 1/3` and `⟨V⟩ = 2/3`, and indeed
`2⟨T⟩ = k⟨V⟩` and `E = (1 + k/2)⟨V⟩ = 1`. -/

private abbrev C2 := EuclideanSpace ℂ (Fin 2)

private noncomputable abbrev toOp : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (C2 →L[ℂ] C2) :=
  Matrix.toEuclideanCLM

private noncomputable def Tm : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 3, -1 / 3; -1 / 3, -1 / 3]
private noncomputable def Vm : Matrix (Fin 2) (Fin 2) ℂ := !![2 / 3, 1 / 3; 1 / 3, -2 / 3]
private noncomputable def Hm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private noncomputable def Dm : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I / 2; -Complex.I / 2, 0]

private lemma Tm_add_Vm : Tm + Vm = Hm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Tm, Vm, Hm] <;> norm_num

/-- `[σ_z, −σ_y/2] = i σ_x = i (V − 2T)`. -/
private lemma Hm_comm : Hm * Dm - Dm * Hm = Complex.I • (Vm - 2 • Tm) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Hm, Dm, Vm, Tm, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The commutator is not zero (its `(0, 1)` entry is `i`). -/
private lemma Hm_comm_ne_zero : Hm * Dm - Dm * Hm ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Hm, Dm, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma two_selfAdjoint : IsSelfAdjoint (toOp Tm + toOp Vm) := by
  rw [← map_add toOp, Tm_add_Vm, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [Hm, Matrix.ofLp_toEuclideanCLM, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec,
    dotProduct]
  try ring

private lemma two_comm : ⁅toOp Tm + toOp Vm, toOp Dm⁆ =
    (((1 : ℝ) : ℂ) * Complex.I) • (toOp Vm - 2 • toOp Tm) := by
  rw [Ring.lie_def, ← map_add toOp, Tm_add_Vm, ← map_mul toOp, ← map_mul toOp, ← map_sub toOp,
    Hm_comm, map_smul, map_sub, map_nsmul]
  simp

private lemma two_eig : (toOp Tm + toOp Vm) (EuclideanSpace.single 0 1) =
    ((1 : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
  rw [← map_add toOp, Tm_add_Vm]
  ext i; fin_cases i <;>
    simp [Hm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma two_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by
  simp

/-- Test 3a: the two-level system satisfies every hypothesis of `virial_homogeneous` with a
non-zero commutator, giving `2⟨T⟩ = 1·⟨V⟩`. -/
example : 2 * inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (toOp Tm (EuclideanSpace.single 0 1)) =
    ((1 : ℝ) : ℂ) * inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (toOp Vm (EuclideanSpace.single 0 1)) :=
  virial_homogeneous (toOp Tm) (toOp Vm) (toOp Dm) (toOp Vm) two_selfAdjoint 1 one_ne_zero
    two_comm 1 (by simp) _ 1 two_eig

/-- Test 3b: `E = (1 + k/2)⟨V⟩` for the two-level system with `k = 1`, `E = 1`. -/
example : ((1 : ℝ) : ℂ) = (1 + ((1 : ℝ) : ℂ) / 2) *
    inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) (toOp Vm (EuclideanSpace.single 0 1)) :=
  virial_energy_potential (toOp Tm) (toOp Vm) (toOp Dm) (toOp Vm) two_selfAdjoint 1 one_ne_zero
    two_comm 1 (by simp) _ two_norm 1 two_eig

/-- Test 3c (known answer, direct): `⟨T⟩ = 1/3` and `⟨V⟩ = 2/3` in `e₀`, consistent with 3a/3b. -/
example : inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (toOp Tm (EuclideanSpace.single 0 1)) = 1 / 3 ∧
    inner ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
      (toOp Vm (EuclideanSpace.single 0 1)) = 2 / 3 := by
  constructor <;>
    simp [EuclideanSpace.inner_single_left, Tm, Vm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]

end Coelestis.QuantumFoundations.Test
