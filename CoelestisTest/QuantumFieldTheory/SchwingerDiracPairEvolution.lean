import Coelestis.QuantumFieldTheory.SchwingerDiracPairEvolution

/-! Checks for the canonical finite-time electron–positron Hamiltonian. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : ∃ u v : ℝ → ℂ, IsSchwingerDiracMode 1 0 1 u v ∧
    Complex.normSq (u 0) + Complex.normSq (v 0) = 1 := by
  obtain ⟨u, v, hMode, hNorm, _⟩ := schwinger_dirac_exists_incoming 1 0 1 one_pos
  exact ⟨u, v, hMode, hNorm⟩

example : schwingerPairHamiltonian 2 3 0 0 = (-2 : ℂ) ∧
    schwingerPairHamiltonian 2 3 3 0 = (3 : ℂ) ∧
    schwingerPairHamiltonian 2 3 1 1 = (0 : ℂ) := by
  rw [schwinger_pair_hamiltonian_matrix]
  norm_num [Matrix.cons_val_three]

end Coelestis.QuantumFieldTheory
