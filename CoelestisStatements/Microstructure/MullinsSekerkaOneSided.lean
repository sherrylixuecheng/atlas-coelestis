import Mathlib

/-!
# MK-12 · One-sided quasistatic spherical mode instability

The exterior is diffusion limited, with fixed far-field driving Δ, capillary
coefficient Γ, and positive conversion factor M from exterior gradient to
normal velocity. At radius R the radial base gradient is (Δ - 2Γ/R)/R and its
radial derivative is -2/R times that gradient. Write m = ℓ - 1 ≥ 1 for a shape
mode. The linearized curvature correction is m(m+3)Γ/R², and the exterior
decaying harmonic mode has Dirichlet-to-Neumann multiplier -(m+2)/R.
These scalar inputs give the flux perturbation by evaluating the gradient on
the displaced surface. Thresholds are compared over all integer shape modes.
The ℓ = 2 mode is the first to become unstable. The linearization of the
original free-boundary problem, interior transport and nonlinear stability
are left for later work.

Local proof author: GPT-6.2 Sol medium.
-/
set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Base exterior radial gradient at the sphere. -/
noncomputable def mullinsSekerkaBaseGradient (Δ Γ R : ℝ) : ℝ :=
  (Δ - 2 * Γ / R) / R

/-- Threshold numerator for mode ℓ = m + 1. -/
noncomputable def mullinsSekerkaModeFactor (m : ℕ) : ℝ :=
  2 + ((m : ℝ) + 2) * ((m : ℝ) + 3)

/-- The normalized exterior mode (R/r)^(m+2) has the expected boundary derivative. -/
theorem mullinsSekerka_exterior_mode_deriv (m : ℕ) (R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r : ℝ => (R / r) ^ (m + 2)) (-((m : ℝ) + 2) / R) R := by
  sorry

/-- Mode exponent from linearized interfacial flux, per unit normal displacement. -/
noncomputable def mullinsSekerkaModeGrowth (m : ℕ) (Δ Γ R M : ℝ) : ℝ :=
  M * (-2 * mullinsSekerkaBaseGradient Δ Γ R / R -
    ((m : ℝ) + 2) / R *
      ((m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - mullinsSekerkaBaseGradient Δ Γ R))

/-- The spherical mode exponent factors into a positive multiplier and a driving term. -/
theorem mullinsSekerkaModeGrowth_factor (m : ℕ) (Δ Γ R M : ℝ) (hR : 0 < R) :
    mullinsSekerkaModeGrowth m Δ Γ R M =
      M * (m : ℝ) / R ^ 3 * (Δ * R - Γ * mullinsSekerkaModeFactor m) := by
  sorry

/-- For a shape mode with ℓ ≥ 2, the growth exponent is positive above its capillary threshold. -/
theorem mullinsSekerkaModeGrowth_pos_iff (m : ℕ) (Δ Γ R M : ℝ)
    (hm : 0 < m) (hR : 0 < R) (hM : 0 < M) :
    0 < mullinsSekerkaModeGrowth m Δ Γ R M ↔ Γ * mullinsSekerkaModeFactor m < Δ * R := by
  sorry

/-- Every admissible shape mode has a capillary factor at least that of the
quadrupole mode. -/
theorem mullinsSekerkaModeFactor_ge_quadrupole (m : ℕ) (hm : 0 < m) :
    14 ≤ mullinsSekerkaModeFactor m := by
  sorry

/-- The quadrupole (ℓ = 2) is the first growing mode, at radius 14Γ/Δ. -/
theorem mullinsSekerka_shape_instability (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    (∃ m : ℕ, 0 < m ∧ 0 < mullinsSekerkaModeGrowth m Δ Γ R M) ↔ 14 * Γ / Δ < R := by
  sorry

end Coelestis.Microstructure
