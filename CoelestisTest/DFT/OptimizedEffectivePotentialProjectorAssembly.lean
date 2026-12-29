import Coelestis.DFT.OptimizedEffectivePotentialProjectorAssembly

/-! # DF-20 · Degenerate occupied levels on three sites

The occupied energies of sites 0 and 1 are both zero and the empty site's energy
is one. A constant projector onto the first two sites commutes with every
diagonal perturbation, and the zero Hamiltonian and interaction give a constant
projector energy. A separate two-site check evaluates the exchange cancellation
of a rank-one projector. -/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Matrix Coelestis.DFT
open scoped Matrix Topology

private def occupied : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]]
private def virtual (_ : Fin 1) : Fin 3 → ℝ := ![0, 0, 1]
private def potential : Fin 3 → ℝ := ![0, 0, 1]
private def projector : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 0]

/-- All local-minimum hypotheses hold with a repeated occupied energy. -/
example : ∀ x : Fin 3,
    ∑ y, oepKernel (fun i a z => occupied i z * virtual a z) (fun _ => 0) (fun _ => 1)
      x y * potential y =
      oepExchangeSource (fun i a z => occupied i z * virtual a z) (fun _ => 0) (fun _ => 1)
        (oepHxElement (0 : Matrix (Fin 3) (Fin 3) ℝ) occupied virtual) x := by
  refine oep_equation_of_occupied_projector 0 0 (fun _ _ => rfl) (fun _ _ => rfl)
    potential occupied virtual (fun _ => 0) (fun _ => 1) ?_ ?_ ?_ ?_ ?_
    (fun _ => projector) (fun _ => 0) ?_ ?_ ?_ ?_
  · intro i x
    fin_cases i <;> fin_cases x <;> simp [occupied, potential]
  · intro a x
    fin_cases x <;> simp [virtual, potential]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [occupied, Fin.sum_univ_three]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [occupied, virtual, Fin.sum_univ_two]
  · intro i a
    norm_num
  · ext x y
    fin_cases x <;> fin_cases y <;>
      simp [projector, oepDensityMatrix, occupied, Fin.sum_univ_two]
  · intro w
    refine Filter.Eventually.of_forall fun t => ⟨diagonal_transpose _, ?_, ?_⟩
    · rw [projector, diagonal_mul_diagonal]
      congr 1
      ext x
      fin_cases x <;> norm_num
    · rw [zero_add, projector, ← diagonal_smul, diagonal_add]
      exact (commute_diagonal _ _).eq
  · intro w x y
    simpa only [Matrix.zero_apply] using
      (hasDerivAt_const (0 : ℝ) (projector x y))
  · exact isLocalMin_const

/-- The projector of the normalized symmetric orbital has no self-interaction,
and its one-body energy in the two-site hopping matrix is one. -/
example (U : Matrix (Fin 2) (Fin 2) ℝ) :
    oepProjectorEnergy (Matrix.of fun x y => if x = y then 0 else 1) U
      (Matrix.of fun _ _ => 1 / 2) = 1 := by
  norm_num [oepProjectorEnergy, Matrix.of_apply, Fin.sum_univ_two]

end CoelestisTest.DFT
