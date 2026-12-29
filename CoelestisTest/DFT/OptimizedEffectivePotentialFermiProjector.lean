import Coelestis.DFT.OptimizedEffectivePotentialFermiProjector

/-! # DF-20 · Fermi-projector OEP at a degenerate reference potential

Two zero-energy lattice sites are occupied, and the third site has energy one.
The Fermi cut is (1/2). The projector comes from the explicit spectral
calculus. The energy is constant when both Hamiltonian and interaction inputs
are zero, so the local-minimum hypothesis holds. -/

set_option autoImplicit false

open Matrix Coelestis.DFT
open scoped Matrix

namespace CoelestisTest.DFT

private def occupied : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]]
private def virtualOrbital (_ : Fin 1) : Fin 3 → ℝ := ![0, 0, 1]
private def potential : Fin 3 → ℝ := ![0, 0, 1]

/-- All hypotheses of the Fermi-projector OEP equation hold with a degenerate
occupied level and no supplied projector branch. -/
example : ∀ x : Fin 3,
    ∑ y, oepKernel (fun i a z => occupied i z * virtualOrbital a z) (fun _ => 0) (fun _ => 1)
      x y * potential y =
      oepExchangeSource (fun i a z => occupied i z * virtualOrbital a z)
        (fun _ => 0) (fun _ => 1)
        (oepHxElement (0 : Matrix (Fin 3) (Fin 3) ℝ) occupied virtualOrbital) x := by
  refine oep_equation_of_fermiProjector 0 0 (fun _ _ => rfl) (fun _ _ => rfl)
    potential (1 / 2) occupied virtualOrbital (fun _ => 0) (fun _ => 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i x
    fin_cases i <;> fin_cases x <;> simp [occupied, potential]
  · intro a x
    fin_cases x <;> simp [virtualOrbital, potential]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [occupied, Fin.sum_univ_three]
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [occupied, virtualOrbital, Fin.sum_univ_two]
  · intro i
    norm_num
  · intro a
    norm_num
  · simpa only [oepProjectorEnergy, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, mul_zero] using (isLocalMin_const (a := potential) (b := (0 : ℝ)))

/-- A positive cut fills both zero-energy sites of the zero matrix. -/
example : oepFermiProjector 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  unfold oepFermiProjector
  calc
    _ = cfc (fun _ : ℝ => (1 : ℝ)) (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      apply cfc_congr
      intro e he
      have he0 : e = 0 := by simpa [spectrum.zero_eq] using he
      norm_num [he0]
    _ = 1 := cfc_const_one ℝ 0 (IsSelfAdjoint.zero _)

end CoelestisTest.DFT
