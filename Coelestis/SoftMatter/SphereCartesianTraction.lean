import Coelestis.SoftMatter.SphereStrainStokes
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cartesian Newtonian traction of the sphere strain profile (PS-17)

For the no-slip sphere of radius a, use the PS-17 radial coefficients in
the Cartesian velocity u(x) = A(r) Ex + B(r) (x·Ex)x and pressure
p(x) = η C(r) (x·Ex), with r = |x|. The sphere is stationary and n is its
outward unit normal. We use the smooth extension of the profile near a n
to evaluate the boundary gradient. The calculation holds for any matrix E,
including the symmetric trace-free strain used in the physical model.
No condition on E is needed for the boundary identity itself.

Differentiate the Cartesian velocity along a straight line, using both
vanishing boundary coefficients. Contract the two terms of the symmetric
velocity gradient with n and a test direction d. The pressure cancels the
normal correction. This checks the traction used in the stresslet, without
assuming the normal derivative is the full viscous traction. The exterior
PDE, uniqueness and many-sphere averaging are outside this result.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.SoftMatter

/-- Cartesian velocity projected onto a fixed vector d. -/
noncomputable def sphereCartesianVelocity (a : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (d x : Fin 3 → ℝ) : ℝ :=
  let r := Real.sqrt (x ⬝ᵥ x)
  sphereStrainA a r * (d ⬝ᵥ (E *ᵥ x)) +
    sphereStrainB a r * (x ⬝ᵥ (E *ᵥ x)) * (d ⬝ᵥ x)

/-- Projection of the full Newtonian stress tensor applied to the normal. -/
noncomputable def sphereCartesianTraction (a η : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (n d : Fin 3 → ℝ) : ℝ :=
  let x := a • n
  η * (deriv (fun t : ℝ => sphereCartesianVelocity a E d (x + t • n)) 0 +
    deriv (fun t : ℝ => sphereCartesianVelocity a E n (x + t • d)) 0) -
    η * sphereStrainC a (Real.sqrt (x ⬝ᵥ x)) * (x ⬝ᵥ (E *ᵥ x)) * (d ⬝ᵥ n)

/-- Cartesian directional gradient and its symmetric Newtonian traction at the wall. -/
theorem sphere_cartesian_traction (a η : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (n d : Fin 3 → ℝ) (ha : 0 < a) (hn : n ⬝ᵥ n = 1) :
    (∀ v : Fin 3 → ℝ, HasDerivAt
      (fun t : ℝ => sphereCartesianVelocity a E d (a • n + t • v))
      (5 * (n ⬝ᵥ v) * (d ⬝ᵥ (E *ᵥ n) - (n ⬝ᵥ (E *ᵥ n)) * (d ⬝ᵥ n))) 0) ∧
    sphereCartesianTraction a η E n d = 5 * η * (d ⬝ᵥ (E *ᵥ n)) := by
  have hGradient (w v : Fin 3 → ℝ) : HasDerivAt
      (fun t : ℝ => sphereCartesianVelocity a E w (a • n + t • v))
      (5 * (n ⬝ᵥ v) * (w ⬝ᵥ (E *ᵥ n) - (n ⬝ᵥ (E *ᵥ n)) * (w ⬝ᵥ n))) 0 := by
    let x := fun t : ℝ => a • n + t • v
    let r := fun t : ℝ => Real.sqrt (x t ⬝ᵥ x t)
    have hRad : ∀ t, x t ⬝ᵥ x t = a^2 + 2 * a * (n ⬝ᵥ v) * t + (v ⬝ᵥ v) * t^2 := by
      intro t
      simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hn, dotProduct_comm v n]
      ring
    have hr : r 0 = a := by
      simp [r, hRad, Real.sqrt_sq ha.le]
    have hr' : HasDerivAt r (n ⬝ᵥ v) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * a * (n ⬝ᵥ v))).const_add
        (a^2)).add (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (v ⬝ᵥ v))
      have h0 : a^2 + 2 * a * (n ⬝ᵥ v) * 0 + (v ⬝ᵥ v) * 0^2 ≠ 0 := by
        simp [ha.ne']
      simp only [r, hRad]
      apply (h.sqrt h0).congr_deriv
      simp [Real.sqrt_sq ha.le]
      field_simp
    have hA : HasDerivAt (fun t => sphereStrainA a (r t)) (5 / a * (n ⬝ᵥ v)) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (a^5)).div (hr'.pow 5)
        (pow_ne_zero 5 (hr.trans_ne ha.ne'))).const_sub 1
      apply h.congr_deriv
      simp only [Pi.pow_apply, hr, Nat.cast_ofNat]
      field_simp
      ring
    have hB : HasDerivAt (fun t => sphereStrainB a (r t)) (-5 / a^3 * (n ⬝ᵥ v)) 0 := by
      have h₅ := (hasDerivAt_const (0 : ℝ) ((-5 / 2 : ℝ) * a^3)).div (hr'.pow 5)
        (pow_ne_zero 5 (hr.trans_ne ha.ne'))
      have h₇ := (hasDerivAt_const (0 : ℝ) ((5 / 2 : ℝ) * a^5)).div (hr'.pow 7)
        (pow_ne_zero 7 (hr.trans_ne ha.ne'))
      apply (h₅.add h₇).congr_deriv
      simp only [Pi.pow_apply, hr, Nat.cast_ofNat]
      field_simp
      ring
    have hLinear : DifferentiableAt ℝ (fun t => w ⬝ᵥ (E *ᵥ x t)) 0 := by
      simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      fun_prop
    have hQuad : DifferentiableAt ℝ (fun t => x t ⬝ᵥ (E *ᵥ x t)) 0 := by
      simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      fun_prop
    have hProj : DifferentiableAt ℝ (fun t => w ⬝ᵥ x t) 0 := by
      simp only [x, dotProduct_add, dotProduct_smul, smul_eq_mul]
      fun_prop
    have h := (hA.mul hLinear.hasDerivAt).add ((hB.mul hQuad.hasDerivAt).mul hProj.hasDerivAt)
    apply h.congr_deriv
    have hWall := sphere_strain_no_slip a a 0 0 0 ha ha
    simp only [hr, hWall.1, hWall.2.1, zero_mul, x, Pi.mul_apply, zero_smul, add_zero,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
    ring
  refine ⟨hGradient d, ?_⟩
  have hRadius : Real.sqrt ((a • n) ⬝ᵥ (a • n)) = a := by
    simp [hn, ← pow_two, Real.sqrt_sq ha.le]
  unfold sphereCartesianTraction
  dsimp only
  rw [hRadius, (hGradient d n).deriv, (hGradient n d).deriv]
  simp only [hn, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [show a * (a * (n ⬝ᵥ (E *ᵥ n))) = a^2 * (n ⬝ᵥ (E *ᵥ n)) by ring,
    sphere_strain_surface_pressure a η _ ha]
  ring

end Coelestis.SoftMatter
