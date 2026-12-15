import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# VR-15 · Two-level Fermi resonance

The proof squares the energy gap, then normalizes the two perpendicular vectors
with components `(g, E₊ - E₁)` and `(-(E₊ - E₁), g)`.


A real symmetric effective Hamiltonian acts in an orthonormal basis consisting of a
fundamental and an overtone of compatible symmetry. Their unperturbed energies are `E₁`
and `E₂`, and the real off-diagonal anharmonic coupling is `g`. This model takes the
two states and their coupling as inputs; it does not represent the symmetry group or
derive its selection rule. The algebra applies at all detunings within this two-state
model.

For intensity sharing the transition amplitudes `μ₁` to the fundamental and `μ₂` to the
overtone are explicit inputs to the strength theorem, with assumptions `μ₁ ≠ 0` and
`μ₂ = 0`. The resulting squared transition strengths use a common scale, without
frequency or population factors. Deriving the Hamiltonian and transition amplitudes
from an anharmonic molecular potential or accounting for other states lies outside this
model.
-/

namespace Coelestis.VibrationRotation

open Matrix

/-- The fundamental is coordinate 0 and the overtone is coordinate 1. -/
def fermiHamiltonian (E₁ E₂ g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E₁, g; g, E₂]

noncomputable def fermiGap (E₁ E₂ g : ℝ) : ℝ :=
  Real.sqrt ((E₁ - E₂)^2 + 4 * g^2)

noncomputable def fermiUpper (E₁ E₂ g : ℝ) : ℝ :=
  (E₁ + E₂ + fermiGap E₁ E₂ g) / 2

noncomputable def fermiLower (E₁ E₂ g : ℝ) : ℝ :=
  (E₁ + E₂ - fermiGap E₁ E₂ g) / 2

/-- The squared transition amplitude for a two-component transition vector and a
state in the fundamental/overtone basis. -/
def fermiStrength (μ₁ μ₂ : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  (μ₁ * v 0 + μ₂ * v 1)^2

/-- Nonzero coupling moves the two energies strictly outside the bare interval. -/
theorem fermi_level_repulsion (E₁ E₂ g : ℝ) (hg : g ≠ 0) :
    fermiLower E₁ E₂ g < min E₁ E₂ ∧ max E₁ E₂ < fermiUpper E₁ E₂ g := by
  have hs : (fermiGap E₁ E₂ g)^2 = (E₁ - E₂)^2 + 4 * g^2 :=
    Real.sq_sqrt (by positivity)
  have hn : 0 ≤ fermiGap E₁ E₂ g := Real.sqrt_nonneg _
  have hg2 : 0 < g^2 := sq_pos_of_ne_zero hg
  have hpos : E₁ - E₂ < fermiGap E₁ E₂ g := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h) (by linarith :
      0 ≤ E₁ - E₂ + fermiGap E₁ E₂ g)
    nlinarith
  have hneg : E₂ - E₁ < fermiGap E₁ E₂ g := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h) (by linarith :
      0 ≤ E₂ - E₁ + fermiGap E₁ E₂ g)
    nlinarith
  unfold fermiUpper fermiLower
  exact ⟨lt_min (by linarith) (by linarith), max_lt (by linarith) (by linarith)⟩

/-- The split energies have an orthonormal eigenbasis with strictly shared strength
when the fundamental transition is bright and the overtone transition is dark. The
transition amplitudes are explicit hypotheses; the fractions give their distribution. -/
theorem fermi_mixing_strengths (E₁ E₂ g μ₁ μ₂ : ℝ)
    (hg : g ≠ 0) (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ = 0) :
    let a := fermiUpper E₁ E₂ g - E₁
    let H := fermiHamiltonian E₁ E₂ g
    ∃ u v : Fin 2 → ℝ,
      H *ᵥ u = fermiUpper E₁ E₂ g • u ∧
      H *ᵥ v = fermiLower E₁ E₂ g • v ∧
      u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
      fermiStrength μ₁ μ₂ u = μ₁^2 * g^2 / (g^2 + a^2) ∧
      fermiStrength μ₁ μ₂ v = μ₁^2 * a^2 / (g^2 + a^2) ∧
      0 < fermiStrength μ₁ μ₂ u ∧ 0 < fermiStrength μ₁ μ₂ v ∧
      fermiStrength μ₁ μ₂ u + fermiStrength μ₁ μ₂ v = μ₁^2 := by
  let U := fermiUpper E₁ E₂ g
  let L := fermiLower E₁ E₂ g
  let a := U - E₁
  let r := Real.sqrt (g^2 + a^2)
  have ha : 0 < a := sub_pos.mpr
    (lt_of_le_of_lt (le_max_left _ _) (fermi_level_repulsion E₁ E₂ g hg).2)
  have hnorm : 0 < g^2 + a^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hg) (sq_nonneg a)
  have hr : 0 < r := Real.sqrt_pos.2 hnorm
  have hr2 : r^2 = g^2 + a^2 := Real.sq_sqrt hnorm.le
  have hs : (fermiGap E₁ E₂ g)^2 = (E₁ - E₂)^2 + 4 * g^2 :=
    Real.sq_sqrt (by positivity)
  have hsum : U + L = E₁ + E₂ := by
    dsimp [U, L, fermiUpper, fermiLower]
    ring
  have hchar : g*g = a * (U - E₂) := by
    dsimp [a, U, fermiUpper]
    nlinarith only [hs]
  change ∃ u v : Fin 2 → ℝ, _
  refine ⟨![g/r, a/r], ![-a/r, g/r], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [fermiHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hr.ne']
    · dsimp [a]
      ring
    · linear_combination hchar
  · ext i
    fin_cases i <;>
      simp [fermiHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp [hr.ne']
    · dsimp [a] at *
      linear_combination hchar + (U-E₁)*hsum
    · dsimp [a, L] at *
      linear_combination -hsum
  · simp [dotProduct, Fin.sum_univ_two, ← sq]
    rw [div_pow, div_pow, ← add_div, hr2, div_self hnorm.ne']
  · simp [dotProduct, Fin.sum_univ_two, ← sq, div_pow, ← add_div, hr2, add_comm (a^2) (g^2), hnorm.ne']
  · simp [dotProduct, Fin.sum_univ_two]
    ring
  · change (μ₁ * (g/r) + μ₂ * (a/r))^2 = μ₁^2 * g^2 / (g^2 + a^2)
    rw [hμ₂, zero_mul, add_zero]
    simp [← mul_div_assoc, div_pow, mul_pow, hr2]
  · change (μ₁ * (-a/r) + μ₂ * (g/r))^2 = μ₁^2 * a^2 / (g^2 + a^2)
    rw [hμ₂, zero_mul, add_zero]
    simp [← mul_div_assoc, div_pow, mul_pow, hr2]
  · change 0 < (μ₁ * (g/r) + μ₂ * (a/r))^2
    rw [hμ₂, zero_mul, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero hμ₁ (div_ne_zero hg hr.ne'))
  · change 0 < (μ₁ * (-a/r) + μ₂ * (g/r))^2
    rw [hμ₂, zero_mul, add_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero hμ₁ (div_ne_zero (neg_ne_zero.mpr ha.ne') hr.ne'))
  · change (μ₁ * (g/r) + μ₂ * (a/r))^2 +
        (μ₁ * (-a/r) + μ₂ * (g/r))^2 = μ₁^2
    rw [hμ₂, zero_mul, zero_mul, add_zero, add_zero]
    simp [← mul_div_assoc, div_pow, mul_pow, hr2]
    field_simp [hnorm.ne']

end Coelestis.VibrationRotation
