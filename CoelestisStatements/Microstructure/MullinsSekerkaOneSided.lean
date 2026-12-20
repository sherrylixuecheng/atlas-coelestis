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
  have hratio : HasDerivAt (fun r : ℝ => R / r) (-1 / R) R := by
    have hi := ((hasDerivAt_id R).inv hR.ne').const_mul R
    refine (show HasDerivAt (fun r : ℝ => R / r) (R * (-(1 : ℝ) / R ^ 2)) R by
      simpa [div_eq_mul_inv, id] using hi).congr_deriv ?_
    field_simp [hR.ne']
    <;> ring
  refine (hratio.pow (m + 2)).congr_deriv ?_
  simp [hR.ne', Nat.cast_add]
  <;> ring

/-- Mode exponent from linearized interfacial flux, per unit normal displacement. -/
noncomputable def mullinsSekerkaModeGrowth (m : ℕ) (Δ Γ R M : ℝ) : ℝ :=
  M * (-2 * mullinsSekerkaBaseGradient Δ Γ R / R -
    ((m : ℝ) + 2) / R *
      ((m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - mullinsSekerkaBaseGradient Δ Γ R))

/-- The spherical mode exponent factors into a positive multiplier and a driving term. -/
theorem mullinsSekerkaModeGrowth_factor (m : ℕ) (Δ Γ R M : ℝ) (hR : 0 < R) :
    mullinsSekerkaModeGrowth m Δ Γ R M =
      M * (m : ℝ) / R ^ 3 * (Δ * R - Γ * mullinsSekerkaModeFactor m) := by
  unfold mullinsSekerkaModeGrowth mullinsSekerkaModeFactor mullinsSekerkaBaseGradient
  field_simp [hR.ne']
  <;> ring

/-- For a shape mode with ℓ ≥ 2, the growth exponent is positive above its capillary threshold. -/
theorem mullinsSekerkaModeGrowth_pos_iff (m : ℕ) (Δ Γ R M : ℝ)
    (hm : 0 < m) (hR : 0 < R) (hM : 0 < M) :
    0 < mullinsSekerkaModeGrowth m Δ Γ R M ↔ Γ * mullinsSekerkaModeFactor m < Δ * R := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [mullinsSekerkaModeGrowth_factor m Δ Γ R M hR]
  have hscale : 0 < M * (m : ℝ) / R ^ 3 := by positivity
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hscale.le (sub_nonpos.mpr hn))) h
  · intro h
    exact mul_pos hscale (sub_pos.mpr h)

/-- Every admissible shape mode has a capillary factor at least that of the
quadrupole mode. -/
theorem mullinsSekerkaModeFactor_ge_quadrupole (m : ℕ) (hm : 0 < m) :
    14 ≤ mullinsSekerkaModeFactor m := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold mullinsSekerkaModeFactor
  have hprod : (12 : ℝ) ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
    calc
      12 = 3 * 4 := by norm_num
      _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

/-- The quadrupole (ℓ = 2) is the first growing mode, at radius 14Γ/Δ. -/
theorem mullinsSekerka_shape_instability (Δ Γ R M : ℝ)
    (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    (∃ m : ℕ, 0 < m ∧ 0 < mullinsSekerkaModeGrowth m Δ Γ R M) ↔ 14 * Γ / Δ < R := by
  rw [div_lt_iff₀ hΔ]
  constructor
  · rintro ⟨m, hm, hg⟩
    have hcrit := (mullinsSekerkaModeGrowth_pos_iff m Δ Γ R M hm hR hM).mp hg
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hprod : (12 : ℝ) ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
      calc
        12 = 3 * 4 := by norm_num
        _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 3) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hf : (14 : ℝ) ≤ mullinsSekerkaModeFactor m := by
      unfold mullinsSekerkaModeFactor
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hf hΓ]
  · intro h
    refine ⟨1, by norm_num, (mullinsSekerkaModeGrowth_pos_iff 1 Δ Γ R M (by norm_num) hR hM).mpr ?_⟩
    norm_num [mullinsSekerkaModeFactor]
    linarith

end Coelestis.Microstructure
