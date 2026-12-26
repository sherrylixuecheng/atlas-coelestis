import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CR-08 · Truncated coupled-cluster energies are not variational

Basis: reference, two single excitations, their double excitation. The Hamiltonian is real
symmetric; the cluster operator `T = -(X₁ + X₂) / 2` contains single excitations only and
satisfies both singles-projected amplitude equations. The projected energy is `-1`, strictly
below every expectation value of the Hamiltonian on real unit vectors, because `H + 1` is a sum
of squares. The residual on the omitted double excitation is `7 / 4`, so the full
coupled-cluster equations fail, as they must.

Proof idea: `T³ = 0`, so the exponential is a quadratic polynomial and the transformed matrix is
explicit; complete squares for `H + 1`.

Not covered: size-consistency (`CR-10`) and error bounds for truncated theories.
Catalogue id CR-08.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix FQChem.VariationalMethods NormedSpace

/-- The real symmetric Hamiltonian in the basis reference, single 1, single 2, double. -/
def truncCCReal : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, 0; 1, 2, 0, 2; 1, 0, 1, 0; 0, 2, 0, 10]

/-- The same Hamiltonian with complex entries. -/
def truncCCHamiltonian : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 0; 1, 2, 0, 2; 1, 0, 1, 0; 0, 2, 0, 10]

/-- Single excitations of two independent modes, each with amplitude `-1/2`. -/
noncomputable def truncCCCluster : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; -(1 / 2), 0, 0, 0; -(1 / 2), 0, 0, 0; 0, -(1 / 2), -(1 / 2), 0]

/-- The Hamiltonian is Hermitian. -/
theorem truncCCHamiltonian_isHermitian : truncCCHamiltonian.IsHermitian := by
  sorry

/-- The similarity-transformed Hamiltonian. The zeros in the first column are the two
singles-projected amplitude equations. -/
theorem truncCC_transformed : transformed truncCCHamiltonian truncCCCluster =
    !![-1, 1, 1, 0; 0, 3 / 2, -(1 / 2), 2; 0, 1 / 2, 3 / 2, 0;
      7 / 4, -(9 / 4), -(19 / 4), 11] := by
  sorry

/-- Singles amplitude equations hold and the projected energy is `-1`. -/
theorem truncCC_equations :
    transformed truncCCHamiltonian truncCCCluster 1 0 = 0 ∧
    transformed truncCCHamiltonian truncCCCluster 2 0 = 0 ∧
    transformed truncCCHamiltonian truncCCCluster 0 0 = -1 := by
  sorry

/-- Every nonzero real vector has expectation value strictly above the projected energy. -/
theorem truncCC_energy_below_expectation (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    -(v ⬝ᵥ v) < v ⬝ᵥ (truncCCReal *ᵥ v) := by
  sorry

end Coelestis.Correlation
