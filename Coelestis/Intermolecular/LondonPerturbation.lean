import Coelestis.Intermolecular.LongRangePerturbation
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
  have hC : 0 ≤ londonC6 eA eB gA gB dip := by
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro b hb
    exact div_nonneg (Complex.normSq_nonneg _)
      (add_pos (sub_pos.mpr (hA a (Finset.ne_of_mem_erase ha)))
        (sub_pos.mpr (hB b (Finset.ne_of_mem_erase hb)))).le
  have hIndA : inductionEnergyA eA eB V gA gB = 0 := by
    unfold inductionEnergyA longRangeTerm
    simp [hScale, hNoB]
  have hIndB : inductionEnergyB eA eB V gA gB = 0 := by
    unfold inductionEnergyB longRangeTerm
    simp [hScale, hNoA]
  have hDisp : dispersionEnergy eA eB V gA gB =
      QM.Dispersion.londonPotential (londonC6 eA eB gA gB dip) R := by
    unfold dispersionEnergy QM.Dispersion.londonPotential londonC6
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have hGap : 0 < (eA a - eA gA) + (eB b - eB gB) :=
      add_pos (sub_pos.mpr (hA a (Finset.ne_of_mem_erase ha)))
        (sub_pos.mpr (hB b (Finset.ne_of_mem_erase hb)))
    simp only [longRangeTerm, hScale, Complex.normSq_div, map_pow, Complex.normSq_ofReal]
    have hGapEq : productEnergy eA eB (gA, gB) - productEnergy eA eB (a, b) =
        -((eA a - eA gA) + (eB b - eB gB)) := by
      unfold productEnergy
      ring
    rw [hGapEq]
    have hR0 : R ≠ 0 := hR.ne'
    field_simp
  obtain ⟨hExists, hUniq⟩ := longRangePerturbation_coefficients eA eB V gA gB hA hB hHerm
  refine ⟨hC, hExists, ?_⟩
  intro a b E₁ E₂ h
  obtain ⟨hFirst, hSecond⟩ := hUniq a b E₁ E₂ h
  refine ⟨?_, ?_⟩
  · simpa [hScale, hNoA] using hFirst
  · simpa [hIndA, hIndB, hDisp] using hSecond

end Coelestis.Intermolecular
