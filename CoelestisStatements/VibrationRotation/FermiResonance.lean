import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# VR-15 · Two-level Fermi resonance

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
  sorry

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
  sorry

end Coelestis.VibrationRotation
