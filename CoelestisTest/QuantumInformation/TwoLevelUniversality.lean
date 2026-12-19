import Coelestis.QuantumInformation.TwoLevelUniversality

/-!
# Tests for QI-124 · Two-level unitaries generate U(d)

1. **The hypotheses can hold together** (the statements are not vacuous): `d = 2` satisfies
   `2 ≤ d`, the identity is unitary, and the embedded matrix `[[0, 1], [-1, 0]]` on coordinates
   `(0, 2)` of `ℂ³` is a two-level unitary.
2. **Known answers**:
   * the placement convention of `twoLevelEmbed`: on `ℂ³` with `(i, j) = (0, 2)`, entry
     `(2, 0)` is `G 1 0`, entry `(0, 2)` is `G 0 1`, entry `(1, 1)` is `1` and entry `(0, 1)`
     is `0`;
   * the bound `d (d - 1) / 2` is `1` for a qubit and `3` for a qutrit.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation

/-- Witness: the hypotheses of `exists_twoLevel_prod_eq` hold for `d = 2`, `U = 1`. -/
example : ∃ L : List (Matrix (Fin 2) (Fin 2) ℂ), L.length ≤ 2 * (2 - 1) / 2 ∧
    (∀ V ∈ L, IsTwoLevelUnitary V) ∧ L.prod = 1 :=
  exists_twoLevel_prod_eq le_rfl 1 (one_mem _)

/-- Witness: `[[0, 1], [-1, 0]]` on coordinates `(0, 2)` of `ℂ³` is a two-level unitary. -/
example : IsTwoLevelUnitary
    (twoLevelEmbed (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 3) 2) :=
  ⟨0, 2, by decide, _, su2_mem_unitaryGroup 0 1 0 1 (by simp) (by simp) (by norm_num), rfl⟩

example (G : Matrix (Fin 2) (Fin 2) ℂ) : twoLevelEmbed G (0 : Fin 3) 2 2 0 = G 1 0 := by
  simp [twoLevelEmbed]

example (G : Matrix (Fin 2) (Fin 2) ℂ) : twoLevelEmbed G (0 : Fin 3) 2 0 2 = G 0 1 := by
  simp [twoLevelEmbed]

example (G : Matrix (Fin 2) (Fin 2) ℂ) : twoLevelEmbed G (0 : Fin 3) 2 1 1 = 1 := by
  simp [twoLevelEmbed]

example (G : Matrix (Fin 2) (Fin 2) ℂ) : twoLevelEmbed G (0 : Fin 3) 2 0 1 = 0 := by
  simp [twoLevelEmbed]

example : 2 * (2 - 1) / 2 = 1 := by norm_num

example : 3 * (3 - 1) / 2 = 3 := by norm_num

end Coelestis.QuantumInformation.Test
