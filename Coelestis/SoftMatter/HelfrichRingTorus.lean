import Mathlib

/-!
# PS-20 · Gaussian Helfrich term for a smooth ring torus

Use the angular first and second fundamental forms of a ring torus with
major radius R and tube radius r, where 0 < r < R. The Gaussian curvature
times the surface area density reduces to cos θ. Integrating over both
angles gives zero, the genus-one value. The fundamental form coefficients
are supplied by the explicit angular formulas. General smooth surfaces
and approximation by triangulations remain outside this calculation.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Determinant ratio of the torus second and first forms in angular coordinates. -/
noncomputable def ringTorusGaussian (R r θ : ℝ) : ℝ :=
  (r * ((R + r * Real.cos θ) * Real.cos θ)) /
    (r ^ 2 * (R + r * Real.cos θ) ^ 2)
/-- Curvature weighted by the ring torus angular area density. -/
theorem ring_torus_gaussian_area (R r θ : ℝ) (hr : 0 < r) (hR : r < R) :
    ringTorusGaussian R r θ * (r * (R + r * Real.cos θ)) = Real.cos θ := by
  have hρ : 0 < R + r * Real.cos θ := by
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) hr.le
    linarith
  unfold ringTorusGaussian
  field_simp [hr.ne', hρ.ne'] <;> ring

/-- Any constant Gaussian modulus contributes zero to the ring torus energy. -/
theorem ring_torus_gaussian_energy (R r κbar : ℝ) (hr : 0 < r) (hR : r < R) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.pi * κbar) * (ringTorusGaussian R r θ * (r * (R + r * Real.cos θ)))) = 0 := by
  simp_rw [ring_torus_gaussian_area R r _ hr hR]
  rw [intervalIntegral.integral_const_mul, integral_cos]
  simp

end Coelestis.SoftMatter
