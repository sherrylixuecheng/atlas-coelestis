import Coelestis.StatMech.MolecularEquilibriumConstant

/-!
# Tests for SM-101 · Equilibrium constant from molecular partition functions

Isomerization `A ⇌ B` (`ν_A = −1`, `ν_B = +1`) of two-level molecules. Species `A` has levels
`0, a` and species `B` has levels `0, b`, measured from their reference energies `E_A, E_B`.
With equal translational factors `τ = 1`, the equilibrium constant is
`K = (1 + e^{−βb}) / (1 + e^{−βa}) · e^{−β(E_B − E_A)}`.
-/

namespace Coelestis.StatMech

/-- Stoichiometry of the isomerization `A ⇌ B`. -/
private def isomerNu : Fin 2 → ℤ := ![-1, 1]

/-- Two-level internal energies: species `0` (`A`) has gap `a`, species `1` (`B`) gap `b`. -/
private noncomputable def twoLevel (a b : ℝ) : ∀ _ : Fin 2, Fin 2 → ℝ := fun i => ![0, ![a, b] i]

/-- Known answer: the two-level internal partition function is `1 + e^{−βa}`. -/
example (β a b : ℝ) :
    internalPartition (L := fun _ : Fin 2 => Fin 2) β (twoLevel a b) 0 =
      1 + Real.exp (-β * a) := by
  simp [internalPartition, twoLevel, Fin.sum_univ_two]

/-- Known answer: the isomerization equilibrium constant. -/
example (β a b EA EB : ℝ) :
    equilibriumConstant (L := fun _ : Fin 2 => Fin 2) β (fun _ => (1 : ℝ)) (twoLevel a b)
        ![EA, EB] isomerNu =
      (1 + Real.exp (-β * b)) / (1 + Real.exp (-β * a)) * Real.exp (-β * (EB - EA)) := by
  simp [equilibriumConstant, internalPartition, twoLevel, isomerNu, Fin.sum_univ_two,
    Fin.prod_univ_two]
  ring_nf

/-- Witness: two identical species with one molecule each are in equilibrium at
`β = V = τ = 1`. -/
private theorem isomer_witness_equilibrium :
    chemicalEquilibrium (L := fun _ : Fin 2 => Fin 2) 1 1 (fun _ => (1 : ℝ)) (twoLevel 0 0)
      ![0, 0] isomerNu ![1, 1] := by
  simp [chemicalEquilibrium, idealChemicalPotential, molecularPartition, internalPartition,
    twoLevel, isomerNu, Fin.sum_univ_two]

/-- The hypotheses of the main theorem hold together, and it yields mass action for the
witness. -/
example :
    ∏ i, ((![1, 1] : Fin 2 → ℝ) i / 1) ^ isomerNu i =
      equilibriumConstant (L := fun _ : Fin 2 => Fin 2) 1 (fun _ => (1 : ℝ)) (twoLevel 0 0)
        ![0, 0] isomerNu :=
  (chemicalEquilibrium_iff_massAction isomerNu one_pos one_pos (fun _ => one_pos)
      (by intro i; fin_cases i <;> simp)).1 isomer_witness_equilibrium

end Coelestis.StatMech
