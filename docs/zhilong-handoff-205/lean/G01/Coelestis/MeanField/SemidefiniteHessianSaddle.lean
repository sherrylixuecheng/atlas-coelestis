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

private theorem hasDerivAt_line (p t : ℝ) : HasDerivAt (fun u : ℝ => u * p) p t := by
  simpa using (hasDerivAt_id t).mul_const p

private theorem hasDerivAt_cos_line (p t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (u * p)) (-Real.sin (t * p) * p) t :=
  (Real.hasDerivAt_cos (t * p)).comp t (hasDerivAt_line p t)

private theorem hasDerivAt_sin_line (p t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (u * p)) (Real.cos (t * p) * p) t :=
  (Real.hasDerivAt_sin (t * p)).comp t (hasDerivAt_line p t)

/-- The slope is the derivative of the energy along every line through the origin. -/
theorem twoSpinEnergy_hasDerivAt (p q t : ℝ) :
    HasDerivAt (fun u => twoSpinEnergy (u * p) (u * q)) (twoSpinSlope p q t) t := by
  have cp := hasDerivAt_cos_line p t
  have cq := hasDerivAt_cos_line q t
  have sp := hasDerivAt_sin_line p t
  have sq := hasDerivAt_sin_line q t
  have h := ((cp.add cq).sub ((cp.const_mul 2).mul cq)).sub (sp.mul sq)
  change HasDerivAt (fun u => Real.cos (u * p) + Real.cos (u * q) -
    2 * Real.cos (u * p) * Real.cos (u * q) - Real.sin (u * p) * Real.sin (u * q)) _ t
  refine h.congr_deriv ?_
  unfold twoSpinSlope
  ring

/-- The origin is stationary. -/
theorem twoSpinSlope_zero (p q : ℝ) : twoSpinSlope p q 0 = 0 := by
  simp [twoSpinSlope]

/-- The second derivative at the origin in direction `(p, q)` is `(p - q)²`, hence
nonnegative. -/
theorem twoSpinSlope_hasDerivAt_zero (p q : ℝ) :
    HasDerivAt (twoSpinSlope p q) ((p - q) ^ 2) 0 := by
  have cp := hasDerivAt_cos_line p 0
  have cq := hasDerivAt_cos_line q 0
  have sp := hasDerivAt_sin_line p 0
  have sq := hasDerivAt_sin_line q 0
  have h := (((sp.mul_const p).neg.sub (sq.mul_const q)).add
    ((((sp.mul_const p).mul cq).add (cp.mul (sq.mul_const q))).const_mul 2)).sub
    (((cp.mul_const p).mul sq).add (sp.mul (cq.mul_const q)))
  change HasDerivAt (fun t => -(Real.sin (t * p) * p) - Real.sin (t * q) * q +
    2 * (Real.sin (t * p) * p * Real.cos (t * q) + Real.cos (t * p) * (Real.sin (t * q) * q)) -
    (Real.cos (t * p) * p * Real.sin (t * q) + Real.sin (t * p) * (Real.cos (t * q) * q))) _ 0
  refine h.congr_deriv ?_
  simp only [zero_mul, Real.sin_zero, Real.cos_zero]
  ring

/-- On the diagonal the energy is minus a square. -/
theorem twoSpinEnergy_diagonal (θ : ℝ) :
    twoSpinEnergy θ θ = -(1 - Real.cos θ) ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  unfold twoSpinEnergy
  nlinarith [h]

/-- Arbitrarily close to the stationary point there are angles of lower energy. -/
theorem twoSpinEnergy_not_local_min {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < ε ∧ twoSpinEnergy θ θ < twoSpinEnergy 0 0 := by
  refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos,
    (min_le_left _ _).trans_lt (by linarith), ?_⟩
  set θ := min (ε / 2) 1 with hθ
  have hpos : 0 < θ := lt_min (by linarith) one_pos
  have hle : θ ≤ 1 := min_le_right _ _
  have hcos : Real.cos θ < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
      (hle.trans (by linarith [Real.pi_gt_three])) hpos
    rwa [Real.cos_zero] at h
  have hsq : 0 < (1 - Real.cos θ) ^ 2 := pow_pos (sub_pos.mpr hcos) 2
  have h0 : twoSpinEnergy 0 0 = 0 := by
    rw [twoSpinEnergy_diagonal, Real.cos_zero]
    norm_num
  rw [twoSpinEnergy_diagonal, h0]
  linarith

end Coelestis.MeanField
