import CoelestisStatements.Intermolecular.LongRangePerturbation
import QM.Dispersion.London
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# IM-14 · Finite-basis London coefficient from dipolar perturbation

The retained interaction is a Hermitian dipole matrix at fixed orientation
whose ground-to-excited column is the distance-independent dipole amplitude
scaled by `R⁻³`. Vanishing permanent dipoles are represented by zero column
entries whenever either monomer stays in its ground state. Strict monomer
ground minima make all double-excitation gaps positive. The second-order
coefficient is the London potential with a nonnegative finite spectral sum.
The statement concerns formal perturbation coefficients with no control of
higher powers, retardation, exchange, or basis convergence.
-/
namespace Coelestis.Intermolecular

open FQChem.StatePrep.PerturbationTheory

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The finite double-excitation sum for the fixed-orientation London coefficient. -/
noncomputable def londonC6 (eA : α → ℝ) (eB : β → ℝ) (gA : α) (gB : β)
    (dip : α × β → ℂ) : ℝ :=
  ∑ a ∈ Finset.univ.erase gA, ∑ b ∈ Finset.univ.erase gB,
    Complex.normSq (dip (a, b)) / ((eA a - eA gA) + (eB b - eB gB))

/-- The finite-basis second-order coefficient is the pairwise London potential,
and the first-order coefficient vanishes in the absence of permanent dipoles. -/
theorem london_coefficients (eA : α → ℝ) (eB : β → ℝ) (gA : α) (gB : β)
    (dip : α × β → ℂ) (V : Matrix (α × β) (α × β) ℂ) {R : ℝ} (hR : 0 < R)
    (hA : ∀ a, a ≠ gA → eA gA < eA a) (hB : ∀ b, b ≠ gB → eB gB < eB b)
    (hHerm : V.IsHermitian)
    (hScale : ∀ p, V p (gA, gB) = dip p / (R : ℂ) ^ 3)
    (hNoA : ∀ b, dip (gA, b) = 0) (hNoB : ∀ a, dip (a, gB) = 0) :
    0 ≤ londonC6 eA eB gA gB dip ∧
    (∃ a b E₁ E₂, CoefficientEquations (productEnergy eA eB) V (gA, gB) a b E₁ E₂) ∧
    ∀ a b E₁ E₂, CoefficientEquations (productEnergy eA eB) V (gA, gB) a b E₁ E₂ →
      E₁ = 0 ∧ E₂ = (QM.Dispersion.londonPotential (londonC6 eA eB gA gB dip) R : ℝ) := by
  sorry

end Coelestis.Intermolecular
