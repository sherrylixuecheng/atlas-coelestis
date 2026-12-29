import QM.ManyBody.Fock
import Coelestis.QuantumFieldTheory.SchwingerFockPersistence

/-!
# Schwinger one-pair gate as a finite CAR transformation (QF-25)

For one electron and one positron mode, use the canonical annihilators
from the vendored fermionic occupation representation. The pair gate
conjugates these annihilators to the Bogoliubov mixtures of the original
annihilators and the opposite species' creators, with antisymmetric signs.
The two signed relations follow by expressing the canonical operators in the
same order as the pair gate and evaluating the four-state matrices.

The gate is unitary for normalized amplitudes by the finite Fock theorem.
The conjugation calculation is local to one channel. Identification of the
amplitudes and the full implementer with the real-time Dirac evolution
requires separate scattering information.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.QuantumFieldTheory

/-- The four occupations in the order used by the pair gate.
Mode zero is the electron and mode one is the positron. -/
def schwingerPairConfig : Fin 4 → Finset (Fin 2) :=
  ![∅, {1}, {0}, {0, 1}]

/-- The canonical fermionic annihilator in the pair-gate coordinates. -/
def schwingerPairAnn (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  (QM.ManyBody.ann i).submatrix schwingerPairConfig schwingerPairConfig

private theorem schwinger_pairAnn_electron :
    schwingerPairAnn 0 = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp only [schwingerPairAnn, Matrix.submatrix_apply, QM.ManyBody.ann_apply]
  all_goals
    first
    | rw [if_pos (by decide)]
      norm_num [QM.ManyBody.jwSign, QM.ManyBody.below, schwingerPairConfig,
        Finset.filter_singleton, Fin.lt_def, Matrix.cons_val_two, Matrix.cons_val_three]
    | rw [if_neg (by decide)]
      rfl

private theorem schwinger_pairAnn_positron :
    schwingerPairAnn 1 = !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0] := by
  ext m n
  fin_cases m <;> fin_cases n <;>
    simp only [schwingerPairAnn, Matrix.submatrix_apply, QM.ManyBody.ann_apply]
  all_goals
    first
    | rw [if_pos (by decide)]
      norm_num [QM.ManyBody.jwSign, QM.ManyBody.below, schwingerPairConfig,
        Finset.filter_singleton, Fin.lt_def, Matrix.cons_val_two, Matrix.cons_val_three]
    | rw [if_neg (by decide)]
      rfl

/-- Conjugating the canonical mode operators by the pair gate mixes each
annihilator with the opposite species' creator, with opposite pair signs. -/
theorem schwinger_pair_gate_car_conjugation (α β : ℂ) :
    let G := schwingerPairGate α β
    G * schwingerPairAnn 0 * Gᴴ = α • schwingerPairAnn 0 - β • (schwingerPairAnn 1)ᴴ ∧
    G * schwingerPairAnn 1 * Gᴴ = α • schwingerPairAnn 1 + β • (schwingerPairAnn 0)ᴴ := by
  dsimp only
  rw [schwinger_pairAnn_electron, schwinger_pairAnn_positron]
  constructor <;> ext m n <;> fin_cases m <;> fin_cases n <;>
    simp [schwingerPairGate, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.sum_univ_four, smul_eq_mul] <;> ring

end Coelestis.QuantumFieldTheory
