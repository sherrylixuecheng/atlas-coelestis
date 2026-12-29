import Coelestis.SoftMatter.SphereStrainStokes

open Coelestis.SoftMatter

example : sphereStrainA 1 1 = 0 ∧ sphereStrainB 1 1 = 0 :=
  ⟨(sphere_strain_no_slip 1 1 1 1 1 (by norm_num) (by norm_num)).1,
    (sphere_strain_no_slip 1 1 1 1 1 (by norm_num) (by norm_num)).2.1⟩

example : deriv (sphereStrainA 1) 2 / 2 + 2 * deriv (sphereStrainB 1) 2 +
    5 * sphereStrainB 1 2 = 0 :=
  (sphere_strain_radial_stokes 1 2 (by norm_num)).1

-- [R-MK04-PS17 2026-12-25] appended tests

/-! ### Tests for PS-17.9–PS-17.10 (R-MK04-PS17, 2026-12-25)

Witness: `a = 1`, `η = 1`, `rate = 1` satisfy the hypotheses. Known answers: the profile traction
for `a = 2`, `η = 3`, `(E n)ᵢ = 1` is `15` whatever `q` and `nᵢ`; the stresslet integrated from the
profile traction for `a = η = rate = 1` is `20π/3`. -/

/-- Known answer: traction `5 η w = 15` for `a = 2`, `η = 3`, `w = 1`, `q = 7`, `nᵢ = 5`. -/
example : sphereStrainProfileTraction 2 3 1 7 5 = 15 := by
  rw [sphereStrainProfileTraction_eq 2 3 1 7 5 (by norm_num)]
  norm_num

/-- Known answer: the profile stresslet for `a = η = rate = 1` is `20π/3`. -/
example : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
    sphereStrainProfileStressletIntegrand 1 1 1 θ φ) = 20 * Real.pi / 3 := by
  have hPoint : ∀ θ φ : ℝ, sphereStrainProfileStressletIntegrand 1 1 1 θ φ =
      (5 / 2 : ℝ) * 1 * 1 * 1 ^ 3 * Real.sin θ ^ 3 := by
    intro θ φ
    simp only [sphereStrainProfileStressletIntegrand,
      sphereStrainProfileTraction_eq _ _ _ _ _ one_pos]
    linear_combination ((5 / 2 : ℝ) * Real.sin θ ^ 3) * Real.sin_sq_add_cos_sq φ
  simp only [hPoint]
  rw [sphere_strain_shear_stresslet]
  ring

/-- Witness: the hypotheses hold for `a = η = rate = 1`, giving slope `5/2`. -/
example : HasDerivAt (fun fraction : ℝ => (2 * 1 * 1 + (fraction / (4 * Real.pi * 1 ^ 3 / 3)) *
    (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      sphereStrainProfileStressletIntegrand 1 1 1 θ φ)) / (2 * 1)) (5 * 1 / 2) 0 :=
  einstein_viscosity_of_radial_profile 1 1 1 one_pos one_ne_zero
