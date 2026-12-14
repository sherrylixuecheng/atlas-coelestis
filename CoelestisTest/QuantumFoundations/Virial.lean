import Coelestis.QuantumFoundations.Virial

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
abbrev Op := ℂ →L[ℂ] ℂ

/-- The toy Coulomb Hamiltonian `1 + (−2) = −1` is self-adjoint. -/
theorem coulomb_selfAdjoint : IsSelfAdjoint ((1 : Op) + -2) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; simp [map_ofNat]; ring

/-- The commutator hypothesis holds with `D = 0`, `W = (−1)·V`, `ħ = 1`: both sides vanish. -/
theorem coulomb_comm : ⁅(1 : Op) + -2, (0 : Op)⁆ =
    (((1 : ℝ) : ℂ) * Complex.I) • ((-1 : ℂ) • (-2 : Op) - 2 • (1 : Op)) := by
  rw [Ring.lie_def]; simp

/-- `ψ = 1` is an eigenvector of the toy Coulomb Hamiltonian with energy `−1`. -/
theorem coulomb_eig : ((1 : Op) + -2) (1 : ℂ) = ((-1 : ℝ) : ℂ) • (1 : ℂ) := by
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

end Coelestis.QuantumFoundations.Test
