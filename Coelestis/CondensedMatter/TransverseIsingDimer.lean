import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

/-!
# Two-site transverse-field Ising spectrum (CD-51, a finite subcase of CD-24)

The open-chain two-site Hamiltonian is −J X₁X₂ − h(Z₁+Z₂), expressed in the
even parity basis (00, 11) and odd parity basis (01, 10). The two parity blocks
give the exact characteristic polynomial at arbitrary real coupling and field.
The Jordan–Wigner/Bogoliubov solution for arbitrary chain length is a separate
part of the full CD-24 target.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix

/-- Parity blocks of the open two-site transverse-field Ising Hamiltonian. -/
noncomputable def transverseIsingDimerBlock (J h : ℝ) (odd : Bool) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  if odd then !![0, -J; -J, 0] else !![-2 * h, -J; -J, 2 * h]

/-- The Hamiltonian indexed by the parity block and the within-block position. -/
noncomputable def transverseIsingDimer (J h : ℝ) :
    Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℝ :=
  blockDiagonal (transverseIsingDimerBlock J h)

/-- Exact characteristic polynomial of the open chain at length two. -/
theorem transverse_ising_dimer_charpoly (J h E : ℝ) :
    (transverseIsingDimer J h).charpoly.eval E =
      (E ^ 2 - J ^ 2) * (E ^ 2 - (J ^ 2 + 4 * h ^ 2)) := by
  rw [Matrix.eval_charpoly, transverseIsingDimer]
  have hscalar : Matrix.scalar (Fin 2 × Bool) E =
      blockDiagonal (fun _ : Bool => Matrix.scalar (Fin 2) E) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    by_cases hpq : p = q
    · subst q
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, blockDiagonal_apply, hij]
    · simp [Matrix.scalar_apply, blockDiagonal_apply, hpq]
  rw [hscalar, ← blockDiagonal_sub, Matrix.det_blockDiagonal]
  simp [Matrix.det_fin_two, transverseIsingDimerBlock, Matrix.scalar_apply]
  ring

end Coelestis.CondensedMatter
