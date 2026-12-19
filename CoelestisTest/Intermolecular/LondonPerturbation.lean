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

end CoelestisTest.Intermolecular
