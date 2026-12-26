import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MF-07 · A stationary point with positive semidefinite Hessian that is not a local minimum

The product-state (mean-field) energy of the two-spin Hamiltonian
`σ_z⊗1 + 1⊗σ_z - 2 σ_z⊗σ_z - σ_x⊗σ_x`, for unit Bloch vectors at angles `θ`, `φ` from the `z` axis
in the `xz` plane, is `cos θ + cos φ - 2 cos θ cos φ - sin θ sin φ`. At `θ = φ = 0` every
directional first derivative vanishes and the second derivative in direction `(p, q)` is
`(p - q)² ≥ 0`. Along `θ = φ` the energy is `-(1 - cos θ)²`, which is negative arbitrarily close
to the origin. Thus a positive semidefinite stability matrix is necessary for a local minimum but
not sufficient; the flat direction is decided at fourth order.

This file treats the Hartree product energy with two rotation angles. The lift to four spin
orbitals and two electrons, and the complex rotations, are described in the accompanying note.

Proof idea: explicit derivatives along lines, and `sin² + cos² = 1` on the diagonal.
Not covered: the full Hartree–Fock manifold.
Catalogue id MF-07.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.MeanField

/-- Product-state energy of the two spins at polar angles `θ`, `φ`. -/
noncomputable def twoSpinEnergy (θ φ : ℝ) : ℝ :=
  Real.cos θ + Real.cos φ - 2 * Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ

/-- First derivative of the energy along the line `t ↦ (t p, t q)`. -/
noncomputable def twoSpinSlope (p q t : ℝ) : ℝ :=
  -(Real.sin (t * p) * p) - Real.sin (t * q) * q +
    2 * (Real.sin (t * p) * p * Real.cos (t * q) + Real.cos (t * p) * (Real.sin (t * q) * q)) -
    (Real.cos (t * p) * p * Real.sin (t * q) + Real.sin (t * p) * (Real.cos (t * q) * q))

/-- The slope is the derivative of the energy along every line through the origin. -/
theorem twoSpinEnergy_hasDerivAt (p q t : ℝ) :
    HasDerivAt (fun u => twoSpinEnergy (u * p) (u * q)) (twoSpinSlope p q t) t := by
  sorry

/-- The origin is stationary. -/
theorem twoSpinSlope_zero (p q : ℝ) : twoSpinSlope p q 0 = 0 := by
  sorry

/-- The second derivative at the origin in direction `(p, q)` is `(p - q)²`, hence
nonnegative. -/
theorem twoSpinSlope_hasDerivAt_zero (p q : ℝ) :
    HasDerivAt (twoSpinSlope p q) ((p - q) ^ 2) 0 := by
  sorry

/-- On the diagonal the energy is minus a square. -/
theorem twoSpinEnergy_diagonal (θ : ℝ) :
    twoSpinEnergy θ θ = -(1 - Real.cos θ) ^ 2 := by
  sorry

/-- Arbitrarily close to the stationary point there are angles of lower energy. -/
theorem twoSpinEnergy_not_local_min {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < ε ∧ twoSpinEnergy θ θ < twoSpinEnergy 0 0 := by
  sorry

end Coelestis.MeanField
