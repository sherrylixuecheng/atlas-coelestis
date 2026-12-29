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
Catalogue id: DF-04. Proof by GPT-6.2 Sol medium.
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
  simp [frustratedEnergy, frustratedTriangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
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
  let a := Real.sqrt (1 / 3 : ℝ)
  have ha : a ^ 2 = (1 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hChoice (i : Fin 3) : φ i = a ∨ φ i = -a := by
    have hProd : (φ i - a) * (φ i + a) = 0 := by linear_combination hDens i - ha
    exact (mul_eq_zero.mp hProd).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rw [frustratedEnergy_eq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add, mul_zero, add_zero]
  rcases hChoice 0 with h₀ | h₀ <;> rcases hChoice 1 with h₁ | h₁ <;> rcases hChoice 2 with h₂ | h₂ <;>
    rw [h₀, h₁, h₂] <;> nlinarith only [ha]

/-- The value `-2/3` is attained by a real state and `-1` by a complex state, both of
uniform density `1/3`. -/
theorem real_complex_search_gap :
    (∃ φ : Fin 3 → ℝ, (∀ i, φ i ^ 2 = 1 / 3) ∧
      frustratedEnergy (fun i => (φ i : ℂ)) = -(2 / 3)) ∧
    ∃ ψ : Fin 3 → ℂ, (∀ i, Complex.normSq (ψ i) = 1 / 3) ∧ frustratedEnergy ψ = -1 := by
  let a := Real.sqrt (1 / 3 : ℝ)
  have ha : a ^ 2 = (1 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · refine ⟨![a, a, -a], ?_, ?_⟩
    · intro i
      fin_cases i <;> simpa using ha
    · rw [frustratedEnergy_eq]
      simp [Complex.normSq_apply, Complex.add_re, Complex.add_im]
      nlinarith only [ha]
  · let ψ : Fin 3 → ℂ := ![(a : ℂ), ⟨-a / 2, 1 / 2⟩, ⟨-a / 2, -(1 / 2)⟩]
    have hDens (i : Fin 3) : Complex.normSq (ψ i) = 1 / 3 := by
      fin_cases i <;> simp [ψ, Complex.normSq_apply] <;> nlinarith only [ha]
    have hSum : ψ 0 + ψ 1 + ψ 2 = 0 := by
      apply Complex.ext <;> simp [ψ, Complex.add_re, Complex.add_im] <;> ring
    refine ⟨ψ, hDens, ?_⟩
    rw [frustratedEnergy_eq, hSum, hDens 0, hDens 1, hDens 2]
    norm_num

end Coelestis.DFT
