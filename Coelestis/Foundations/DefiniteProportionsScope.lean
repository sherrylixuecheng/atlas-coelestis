import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Scope of mass conservation and definite proportions (FD-03)

Theory: with additive atomic masses, conservation of mass for every assignment of masses is the
same as conservation of every element, while conservation for one particular assignment is
weaker. A nonstoichiometric oxide `Fe_{1-x}O` has an iron mass fraction that depends on `x`.
Assumptions: finitely many elements, additive masses, positive atomic masses, `x < 1`.
Results: the equivalence, the nominal-mass counterexample `N₂` against `CO`, and strict
monotonicity of the iron fraction, so that two compositions never share a mass fraction.
Proof sketch: test masses supported on one element; cross-multiplication of two fractions.
Not covered: binding-energy mass defects and isotopic variation.
Catalogue id: FD-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.Foundations

open scoped BigOperators

/-- Mass is conserved for every mass assignment iff every element count is conserved. -/
theorem mass_conserved_for_all_masses_iff {ε : Type*} [Fintype ε] (a b : ε → ℝ) :
    (∀ mass : ε → ℝ, ∑ q, mass q * a q = ∑ q, mass q * b q) ↔ ∀ q, a q = b q := by
  classical
  constructor
  · intro h q
    have hq := h (fun k => if k = q then 1 else 0)
    simpa using hq
  · intro h mass
    exact Finset.sum_congr rfl fun q _ => by rw [h q]

/-- Counterexample: with integer nominal masses `C = 12, N = 14, O = 16`, the elements counts of
`N₂` and `CO` differ and the total masses agree. Index `0, 1, 2` is `C, N, O`. -/
theorem nominal_mass_does_not_determine_elements :
    ∃ mass a b : Fin 3 → ℝ, (∀ q, 0 < mass q) ∧
      ∑ q, mass q * a q = ∑ q, mass q * b q ∧ a ≠ b := by
  refine ⟨![12, 14, 16], ![0, 2, 0], ![1, 0, 1], ?_, ?_, ?_⟩
  · intro q
    fin_cases q <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

/-- Mass fraction of the metal in `M_{1-x}O`. -/
noncomputable def metalMassFraction (massM massO x : ℝ) : ℝ :=
  (1 - x) * massM / ((1 - x) * massM + massO)

/-- The metal fraction decreases strictly with the vacancy content. -/
theorem metalMassFraction_strictAntiOn {massM massO : ℝ} (hM : 0 < massM) (hO : 0 < massO) :
    StrictAntiOn (metalMassFraction massM massO) (Set.Iio 1) := by
  intro x hx y hy hxy
  have hx' : 0 < 1 - x := sub_pos.mpr hx
  have hy' : 0 < 1 - y := sub_pos.mpr hy
  unfold metalMassFraction
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hxy) (mul_pos hM hO)]

/-- Two different compositions `M_{1-x}O` have different mass fractions, so a phase with a
composition range violates definite proportions. -/
theorem definite_proportions_fail_on_composition_range {massM massO x y : ℝ}
    (hM : 0 < massM) (hO : 0 < massO) (hx : x < 1) (hy : y < 1) (hNe : x ≠ y) :
    metalMassFraction massM massO x ≠ metalMassFraction massM massO y := by
  intro h
  exact hNe ((metalMassFraction_strictAntiOn hM hO).injOn (Set.mem_Iio.mpr hx)
    (Set.mem_Iio.mpr hy) h)

end Coelestis.Foundations
