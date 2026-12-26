import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DF-04 · Real and complex constrained searches differ at fixed density

One particle on a triangle with hopping entry `+1` on each edge (frustrated sign). At the
uniform density `1/3` the energy over real amplitudes is at least `-2/3`, and `-2/3` is
attained, while a complex state of the same density reaches `-1`, the lowest energy of the
matrix. The ground energies of the two searches agree, their density functionals do not.
Hence a density functional defined with real trial states cannot be identified with the
functional defined with complex trial states without an extra argument.

Setting: finite lattice, one particle. Nothing is claimed about the continuum functionals.
Proof sketch: the quadratic form is `|Σψ|² - Σ|ψ|²`. For real amplitudes of equal modulus the
sum of three signs is at least one in absolute value. The cube roots of unity sum to zero.
Catalogue id: DF-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Matrix

/-- Hopping matrix of the frustrated triangle. -/
def frustratedTriangle : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- One-particle energy on the frustrated triangle. -/
noncomputable def frustratedEnergy (ψ : Fin 3 → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (frustratedTriangle *ᵥ ψ)).re

/-- The energy is `|Σψ|² - Σ|ψ|²`. -/
theorem frustratedEnergy_eq (ψ : Fin 3 → ℂ) :
    frustratedEnergy ψ = Complex.normSq (ψ 0 + ψ 1 + ψ 2) -
      (Complex.normSq (ψ 0) + Complex.normSq (ψ 1) + Complex.normSq (ψ 2)) := by
  simp [frustratedEnergy, frustratedTriangle, dotProduct, mulVec, Fin.sum_univ_three,
    Complex.normSq_apply]
  ring

/-- Every normalized complex state has energy at least `-1`. -/
theorem frustratedEnergy_ge (ψ : Fin 3 → ℂ)
    (hNorm : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) + Complex.normSq (ψ 2) = 1) :
    -1 ≤ frustratedEnergy ψ := by
  rw [frustratedEnergy_eq, hNorm]
  linarith [Complex.normSq_nonneg (ψ 0 + ψ 1 + ψ 2)]

/-- Real amplitudes with uniform density have energy at least `-2/3`. -/
theorem real_uniform_energy_ge (φ : Fin 3 → ℝ) (hDens : ∀ i, φ i ^ 2 = 1 / 3) :
    -(2 / 3 : ℝ) ≤ frustratedEnergy (fun i => (φ i : ℂ)) := by
  have hForm : frustratedEnergy (fun i => (φ i : ℂ)) =
      (φ 0 + φ 1 + φ 2) ^ 2 - (φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2) := by
    rw [frustratedEnergy_eq]
    simp only [← Complex.ofReal_add, Complex.normSq_ofReal]
    ring
  have h0 := hDens 0
  have h1 : φ 1 = φ 0 ∨ φ 1 = -φ 0 := sq_eq_sq_iff_eq_or_eq_neg.mp ((hDens 1).trans h0.symm)
  have h2 : φ 2 = φ 0 ∨ φ 2 = -φ 0 := sq_eq_sq_iff_eq_or_eq_neg.mp ((hDens 2).trans h0.symm)
  rw [hForm]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> nlinarith [h0]

/-- The value `-2/3` is attained by a real state and `-1` by a complex state, both of
uniform density `1/3`. -/
theorem real_complex_search_gap :
    (∃ φ : Fin 3 → ℝ, (∀ i, φ i ^ 2 = 1 / 3) ∧
      frustratedEnergy (fun i => (φ i : ℂ)) = -(2 / 3)) ∧
    ∃ ψ : Fin 3 → ℂ, (∀ i, Complex.normSq (ψ i) = 1 / 3) ∧ frustratedEnergy ψ = -1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor
  · refine ⟨![Real.sqrt 3 / 3, Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> nlinarith [hs]
    · rw [frustratedEnergy_eq]
      simp [Complex.normSq_apply]
      nlinarith [hs]
  · refine ⟨![⟨Real.sqrt 3 / 3, 0⟩, ⟨-(Real.sqrt 3 / 6), 1 / 2⟩,
      ⟨-(Real.sqrt 3 / 6), -(1 / 2)⟩], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Complex.normSq_apply] <;> nlinarith [hs]
    · rw [frustratedEnergy_eq]
      simp [Complex.normSq_apply]
      nlinarith [hs]

end Coelestis.DFT
