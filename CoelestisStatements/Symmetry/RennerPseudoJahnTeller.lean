import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# SY-17 · Renner–Teller splitting and pseudo-Jahn–Teller softening

For a spin-free Π doublet of a linear molecule, take a fixed bending plane and a signed
displacement q. A half-turn around the linear axis acts as minus the identity in the
doublet and reverses q. Reflection in the bending plane acts with opposite signs on
the two basis states. We assume the corresponding evenness and reflection commutation
of the electronic block truncated at order two. They remove the linear term and
diagonalize the quadratic term in the reflection basis.

For the pseudo-Jahn–Teller effect, two nondegenerate levels with positive gap Δ mix
through an off-diagonal coupling Fq. Both share the bare elastic energy kq²/2 and
have no diagonal linear term. The exact lower root gives a stiffness correction
−2F²/Δ, with a fourth-order remainder. A positive bare stiffness is overcome
near q = 0 precisely when 2F² > kΔ.

These are static two-state models for one bending or distortion coordinate. They
assume the electronic symmetry actions and neglect other levels, higher-order
couplings, spin and nuclear kinetic energy.

Catalogue: SY-17.1–SY-17.3.
-/

namespace Coelestis.Symmetry

open Matrix

set_option autoImplicit false

/-- Quadratic electronic block in the reflection basis of a Π doublet. -/
def rennerBendingBlock (E₀ : ℝ) (L Q : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  E₀ • 1 + q • L + q ^ 2 • Q

/-- **SY-17.1.** For fixed-plane bending of a Π doublet, evenness and reflection
commutation give two diagonal quadratic branches. Distinct quadratic coefficients
give a nonzero quadratic gap at every nonzero displacement in the model. -/
theorem renner_teller_quadratic_splitting
    (E₀ : ℝ) (L Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hEven : ∀ q, rennerBendingBlock E₀ L Q (-q) = rennerBendingBlock E₀ L Q q)
    (hReflect : ∀ q, (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) *
        rennerBendingBlock E₀ L Q q =
      rennerBendingBlock E₀ L Q q * !![1, 0; 0, -1])
    (hSplit : Q 0 0 ≠ Q 1 1) :
    L = 0 ∧ ∀ q : ℝ,
      rennerBendingBlock E₀ L Q q = !![E₀ + q ^ 2 * Q 0 0, 0; 0, E₀ + q ^ 2 * Q 1 1] ∧
      |(E₀ + q ^ 2 * Q 0 0) - (E₀ + q ^ 2 * Q 1 1)| =
        q ^ 2 * |Q 0 0 - Q 1 1| ∧
      (q ≠ 0 → 0 < q ^ 2 * |Q 0 0 - Q 1 1|) := by
  sorry

/-- Two-level model with a common harmonic stiffness, positive unperturbed gap
and an off-diagonal coupling linear in the displacement. -/
noncomputable def pseudoJahnTellerBlock (E₀ Δ k F q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E₀ + k * q ^ 2 / 2, F * q; F * q, E₀ + Δ + k * q ^ 2 / 2]

/-- The lower adiabatic branch of the two-state model. -/
noncomputable def pseudoJahnTellerLower (E₀ Δ k F q : ℝ) : ℝ :=
  E₀ + k * q ^ 2 / 2 + (Δ - Real.sqrt (Δ ^ 2 + 4 * (F * q) ^ 2)) / 2

/-- **SY-17.2.** The lower root is the least real eigenvalue and has
quadratic coefficient k/2 − F²/Δ with an explicitly bounded fourth-order remainder. -/
theorem pseudo_jahn_teller_curvature
    (E₀ Δ k F : ℝ) (hGap : 0 < Δ) (q : ℝ) :
    let E := pseudoJahnTellerLower E₀ Δ k F q
    let H := pseudoJahnTellerBlock E₀ Δ k F q
    let quad := E₀ + (k / 2 - F ^ 2 / Δ) * q ^ 2
    (H - E • 1).det = 0 ∧
    (∀ energy : ℝ, (H - energy • 1).det = 0 → E ≤ energy) ∧
    0 ≤ E - quad ∧ E - quad ≤ F ^ 4 * q ^ 4 / Δ ^ 3 := by
  sorry

/-- **SY-17.3.** The lower branch of the two-state model is strictly below the
energy at the reference geometry at sufficiently small nonzero displacements
exactly when the pseudo-Jahn–Teller correction exceeds the positive bare stiffness. -/
theorem pseudo_jahn_teller_instability
    (E₀ Δ k F : ℝ) (hGap : 0 < Δ) (hBare : 0 < k) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ q : ℝ, 0 < |q| → |q| < δ →
      pseudoJahnTellerLower E₀ Δ k F q < E₀) ↔ k * Δ < 2 * F ^ 2 := by
  sorry

end Coelestis.Symmetry
