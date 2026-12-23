import Coelestis.Intermolecular.LondonPerturbation

/-! # Two two-level monomers
The only dipole coupling connects the joint ground and double excitation.
With unit excitation gaps the spectral sum is one half. -/
namespace CoelestisTest.Intermolecular

open Coelestis.Intermolecular FQChem.StatePrep.PerturbationTheory

private def energy (b : Bool) : ℝ := if b then 1 else 0

private def dip (p : Bool × Bool) : ℂ := if p = (true, true) then 1 else 0

private def perturbation : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q ↦ if (p = (true, true) ∧ q = (false, false)) ∨
      (q = (true, true) ∧ p = (false, false)) then 1 else 0

example : londonC6 energy energy false false dip = 1 / 2 := by
  norm_num [londonC6, Fintype.univ_bool, energy, dip]

example : ∃ a b E₁ E₂, CoefficientEquations (productEnergy energy energy)
    perturbation (false, false) a b E₁ E₂ := by
  have hGround : ∀ a : Bool, a ≠ false → energy false < energy a := by
    intro a ha
    cases a <;> norm_num [energy] at *
  have hHerm : perturbation.IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [perturbation]
  have h := london_coefficients energy energy false false dip perturbation (R := 1)
    (by norm_num) hGround hGround hHerm (by
      rintro ⟨a,b⟩
      cases a <;> cases b <;> simp [perturbation, dip])
    (by intro b; cases b <;> simp [dip]) (by intro a; cases a <;> simp [dip])
  exact h.2.1


/-! Unequal monomers: gaps `2` and `3`, transition dipole product `2`, separation `R = 2`. -/

private def energyA (b : Bool) : ℝ := if b then 2 else 0

private def energyB (b : Bool) : ℝ := if b then 3 else 0

private def dip2 (p : Bool × Bool) : ℂ := if p = (true, true) then 2 else 0

private noncomputable def perturbation2 : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q ↦ if (p = (true, true) ∧ q = (false, false)) ∨
      (q = (true, true) ∧ p = (false, false)) then 1 / 4 else 0

/-- Known answer: `C₆ = |2|² / (2 + 3) = 4/5`. -/
example : londonC6 energyA energyB false false dip2 = 4 / 5 := by
  norm_num [londonC6, Fintype.univ_bool, energyA, energyB, dip2]

/-- The theorem applies at `R = 2` (coupling `dip / R³ = 1/4`) and gives `0 ≤ C₆`. -/
example : 0 ≤ londonC6 energyA energyB false false dip2 := by
  have hGroundA : ∀ a : Bool, a ≠ false → energyA false < energyA a := by
    intro a ha
    cases a <;> norm_num [energyA] at *
  have hGroundB : ∀ b : Bool, b ≠ false → energyB false < energyB b := by
    intro b hb
    cases b <;> norm_num [energyB] at *
  have hHerm : perturbation2.IsHermitian := by
    apply Matrix.IsHermitian.ext
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [perturbation2]
  exact (london_coefficients energyA energyB false false dip2 perturbation2 (R := 2)
    (by norm_num) hGroundA hGroundB hHerm (by
      rintro ⟨a,b⟩
      cases a <;> cases b <;> norm_num [perturbation2, dip2])
    (by intro b; cases b <;> simp [dip2]) (by intro a; cases a <;> simp [dip2])).1

end CoelestisTest.Intermolecular
