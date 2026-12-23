import Coelestis.Thermodynamics.MassActionGibbs
import Mathlib.Tactic

/-!
Tests for TH-33 on the isomerization `A ⇌ B`: species `false = A`, `true = B`, one element
type with one atom in each species, one mole of atoms in total.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

/-- Element matrix of `A ⇌ B`: each isomer carries one atom of the single element. -/
private noncomputable def isomerAtoms : Matrix Unit Bool ℝ := fun _ _ => 1

/-- One mole of atoms in total. -/
private noncomputable def isomerTotal : Unit → ℝ := fun _ => 1

/-- Half a mole of each isomer. -/
private noncomputable def isomerHalf : Bool → ℝ := fun _ => 1 / 2

/-- Known answer: mole fractions of 1 mol `A` and 3 mol `B`. -/
example : idealMixFraction (fun b : Bool => if b then (3 : ℝ) else 1) true = 3 / 4 := by
  norm_num [idealMixFraction, idealMixTotal, Fintype.sum_bool]

/-- Witness: the composition (1/2, 1/2) satisfies the feasibility hypotheses. -/
private lemma isomerHalf_feasible : PositiveFeasible isomerAtoms isomerTotal isomerHalf := by
  refine ⟨fun _ => by norm_num [isomerHalf], fun _ => ?_⟩
  norm_num [isomerAtoms, isomerHalf, isomerTotal, Fintype.sum_bool]

/-- Witness: all hypotheses of the existence theorem hold together for `A ⇌ B`. -/
example (μ0 : Bool → ℝ) (RT : ℝ) (hRT : 0 < RT) :
    ∃ n, PositiveFeasible isomerAtoms isomerTotal n ∧
      IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible isomerAtoms isomerTotal m} n :=
  idealMix_exists_isMinOn μ0 hRT isomerAtoms isomerTotal
    (fun _ _ => by norm_num [isomerAtoms]) (fun _ => ⟨(), by norm_num [isomerAtoms]⟩)
    ⟨isomerHalf, isomerHalf_feasible⟩

/-- Known answer: for degenerate isomers (`μ_A° = μ_B° = 0`) the equal mixture balances the
chemical potentials, so it minimizes the Gibbs energy. -/
private lemma isomerHalf_isMinOn (RT : ℝ) (hRT : 0 ≤ RT) :
    IsMinOn (idealMixGibbs (fun _ => 0) RT)
      {m | PositiveFeasible isomerAtoms isomerTotal m} isomerHalf := by
  refine idealMix_isMinOn_of_stationary (fun _ => 0) hRT isomerAtoms isomerTotal
    isomerHalf_feasible ?_
  intro ν hν
  have h : ν true + ν false = 0 := by
    have h0 := hν ()
    simpa [isomerAtoms, Fintype.sum_bool] using h0
  have hc : idealMixChemPot (fun _ => (0 : ℝ)) RT isomerHalf false =
      idealMixChemPot (fun _ => (0 : ℝ)) RT isomerHalf true := rfl
  rw [Fintype.sum_bool, hc, ← add_mul, h, zero_mul]

/-- Known answer via uniqueness: every positive minimizer for degenerate isomers is the
50/50 mixture. -/
private lemma isomerTotal_ne_zero : isomerTotal ≠ 0 := by
  intro h
  have h1 := congrFun h ()
  norm_num [isomerTotal] at h1

example (RT : ℝ) (hRT : 0 < RT) (n : Bool → ℝ)
    (hn : PositiveFeasible isomerAtoms isomerTotal n)
    (hmin : IsMinOn (idealMixGibbs (fun _ => 0) RT)
      {m | PositiveFeasible isomerAtoms isomerTotal m} n) :
    n = isomerHalf :=
  idealMix_minimizer_unique (fun _ => 0) hRT isomerAtoms isomerTotal isomerTotal_ne_zero
    isomerHalf_feasible hn (isomerHalf_isMinOn RT hRT.le) hmin

/-- Mass action for `A ⇌ B` with `ν = (−1, +1)`: `x_A^{-1} x_B = exp(−(μ_B° − μ_A°)/RT)`. -/
example (μ0 : Bool → ℝ) (RT : ℝ) (hRT : 0 < RT) (n : Bool → ℝ)
    (hn : PositiveFeasible isomerAtoms isomerTotal n)
    (hmin : IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible isomerAtoms isomerTotal m} n) :
    ∏ i, idealMixFraction n i ^ (fun b : Bool => if b then (1 : ℝ) else -1) i =
      Real.exp (-(∑ i, (fun b : Bool => if b then (1 : ℝ) else -1) i * μ0 i) / RT) :=
  idealMix_massAction_of_isMinOn μ0 hRT isomerAtoms isomerTotal hn hmin
    (fun _ => by norm_num [isomerAtoms, Fintype.sum_bool])

/-- Fully concrete mass action (no abstract hypotheses): degenerate isomers at `RT = 1`, the
50/50 minimizer and the reaction `A → B`, `ν = (−1, +1)`. -/
example :
    ∏ i, idealMixFraction isomerHalf i ^ (fun b : Bool => if b then (1 : ℝ) else -1) i =
      Real.exp (-(∑ i, (fun b : Bool => if b then (1 : ℝ) else -1) i * (fun _ => (0 : ℝ)) i) / 1) :=
  idealMix_massAction_of_isMinOn (fun _ => 0) one_pos isomerAtoms isomerTotal
    isomerHalf_feasible (isomerHalf_isMinOn 1 zero_le_one)
    (fun _ => by norm_num [isomerAtoms, Fintype.sum_bool])

/-- Known answer: at the 50/50 mixture the reaction quotient `x_A^{-1} x_B` is `1`. -/
example :
    ∏ i, idealMixFraction isomerHalf i ^ (fun b : Bool => if b then (1 : ℝ) else -1) i = 1 := by
  norm_num [Fintype.prod_bool, Fintype.sum_bool, idealMixFraction, idealMixTotal, isomerHalf,
    Real.rpow_neg_one]

/-- Concrete existence and uniqueness with non-degenerate standard potentials
`μ_A° = 0`, `μ_B° = 1` at `RT = 1`. -/
example :
    ∃! n, PositiveFeasible isomerAtoms isomerTotal n ∧
      IsMinOn (idealMixGibbs (fun b : Bool => if b then (1 : ℝ) else 0) 1)
        {m | PositiveFeasible isomerAtoms isomerTotal m} n :=
  idealMix_existsUnique_minimizer _ one_pos isomerAtoms isomerTotal isomerTotal_ne_zero
    (fun _ _ => by norm_num [isomerAtoms]) (fun _ => ⟨(), by norm_num [isomerAtoms]⟩)
    ⟨isomerHalf, isomerHalf_feasible⟩

end Coelestis.Thermodynamics
