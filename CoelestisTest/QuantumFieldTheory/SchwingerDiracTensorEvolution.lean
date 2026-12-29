import Coelestis.QuantumFieldTheory.SchwingerDiracTensorEvolution

/-! Checks for two independent finite pair channels. -/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

example : ∃ u v : Fin 2 → ℝ → ℂ,
    (∀ i, IsSchwingerDiracMode 1 0 1 (u i) (v i)) ∧
    ∀ i, Complex.normSq (u i 0) + Complex.normSq (v i 0) = 1 := by
  obtain ⟨u, v, hMode, hNorm, _⟩ := schwinger_dirac_exists_incoming 1 0 1 one_pos
  exact ⟨fun _ => u, fun _ => v, fun _ => hMode, fun _ => hNorm⟩

example : schwingerDiracTensorHamiltonian (ι := Fin 2) (fun _ => 2) (fun _ => 3)
    (fun _ => 0) (fun _ => 0) = (-4 : ℂ) := by
  norm_num [schwingerDiracTensorHamiltonian, schwingerTensorMatrix,
    schwinger_pair_hamiltonian_matrix, Fin.sum_univ_two, Fin.prod_univ_two]

end Coelestis.QuantumFieldTheory
