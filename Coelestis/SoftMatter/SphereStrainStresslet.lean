import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Stresslet of a no-slip sphere in a linear strain (PS-17)

Use the explicit exterior straining-flow profile. Along a ray with outward
normal n, the variables w, q, and nᵢ denote respectively (E n)ᵢ, n·E n,
and the normal component. No slip eliminates tangential velocity derivatives
at the boundary. The radial derivative is tangential; combining its viscous
traction with the pressure term gives 5η E n. For pure shear, integrate the
symmetric traction moment in spherical coordinates. Verification that the
profile solves the exterior Stokes PDE and uniqueness of that flow are separate.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Radial trace of an exterior straining-flow velocity component. -/
noncomputable def sphereStrainRay (a w q ni r : ℝ) : ℝ :=
  (r - a^5 / r^4) * w - (5 / 2 : ℝ) * (a^3 / r^2 - a^5 / r^4) * q * ni

/-- Boundary value, normal derivative, and the resulting traction component. -/
theorem sphere_strain_traction (a η w q ni : ℝ) (hRadius : 0 < a) :
    sphereStrainRay a w q ni a = 0 ∧
      HasDerivAt (sphereStrainRay a w q ni) (5 * (w - q * ni)) a ∧
      η * deriv (sphereStrainRay a w q ni) a - (-5 * η * q) * ni = 5 * η * w := by
  have h₂ := (hasDerivAt_const a (a^3)).div ((hasDerivAt_id a).pow 2) (pow_ne_zero 2 hRadius.ne')
  have h₄ := (hasDerivAt_const a (a^5)).div ((hasDerivAt_id a).pow 4) (pow_ne_zero 4 hRadius.ne')
  have hDeriv := (((hasDerivAt_id a).sub h₄).mul_const w).sub
    ((((h₂.sub h₄).const_mul (5 / 2 : ℝ)).mul_const q).mul_const ni)
  have h : HasDerivAt (sphereStrainRay a w q ni) (5 * (w - q * ni)) a := by
    apply hDeriv.congr_deriv
    dsimp
    field_simp [hRadius.ne']
    ring
  refine ⟨?_, h, ?_⟩
  · unfold sphereStrainRay
    field_simp [hRadius.ne']
    ring
  · rw [h.deriv]
    ring

/-- Symmetric shear traction moment. The sum of equatorial squared normal
components is sin²θ and the area Jacobian contributes another sin θ. -/
theorem sphere_strain_shear_stresslet (a η rate : ℝ) :
    (∫ _φ : ℝ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
      (5 / 2 : ℝ) * η * rate * a^3 * Real.sin θ^3) =
        20 * Real.pi * a^3 * η / 3 * rate := by
  have hsin : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3) = 4 / 3 := by
    norm_num [integral_sin_pow]
  rw [intervalIntegral.integral_const_mul, hsin, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

end Coelestis.SoftMatter
