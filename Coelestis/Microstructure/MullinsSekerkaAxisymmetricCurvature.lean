import Mathlib

/-!
# MK-12 · Curvature linearization of an axisymmetric radial graph

Use a meridional angular chart away from the poles. The radial graph
has local jet (s,p,q) for the radius and its first two polar derivatives.
The outward curvature is the sum of the meridional and azimuthal
principal curvatures. Differentiating these expressions at a sphere
gives −(2a+b cot θ+c)/R² for perturbation jet (a,b,c). A supplied
axisymmetric harmonic equation therefore gives the exact curvature
multiplier used in spherical Mullins–Sekerka analysis. Moving-boundary
transport and nonaxisymmetric graphs are separate.
-/

set_option autoImplicit false
namespace Coelestis.Microstructure

/-- Sum of outward principal curvatures for a radial surface of revolution. -/
noncomputable def axisymmetricRadialCurvature (s p q cotθ : ℝ) : ℝ :=
  let W := Real.sqrt (s ^ 2 + p ^ 2)
  (s ^ 2 + 2 * p ^ 2 - s * q) / W ^ 3 + (s - p * cotθ) / (s * W)

/-- First shape derivative for a perturbed sphere in the given angular chart. -/
theorem mullinsSekerka_axisymmetric_curvature_deriv (R a b c cotθ : ℝ) (hR : 0 < R) :
    HasDerivAt (fun t => axisymmetricRadialCurvature
      (R + t * a) (t * b) (t * c) cotθ)
      (-(2 * a + b * cotθ + c) / R ^ 2) 0 := by
  let s := fun t : ℝ => R + t * a
  let p := fun t : ℝ => t * b
  let q := fun t : ℝ => t * c
  let W := fun t => Real.sqrt (s t ^ 2 + p t ^ 2)
  have hW0 : W 0 = R := by simp [W, s, p, Real.sqrt_sq hR.le]
  have hs : HasDerivAt s a 0 := by
    simpa only [s, one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add R
  have hp : HasDerivAt p b 0 := by
    simpa only [p, one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const b
  have hq : HasDerivAt q c 0 := by
    simpa only [q, one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const c
  have hWs : HasDerivAt (fun t => s t ^ 2 + p t ^ 2) (2 * R * a) 0 := by
    apply ((hs.pow 2).add (hp.pow 2)).congr_deriv
    simp [s, p, mul_comm, mul_left_comm]
  have hW : HasDerivAt W a 0 := by
    apply (hWs.sqrt (by simp [s, p, hR.ne'])).congr_deriv
    change 2 * R * a / (2 * W 0) = a
    rw [hW0]
    field_simp [hR.ne'] <;> ring
  have hMeridian := (((hs.pow 2).add ((hp.pow 2).const_mul 2)).sub (hs.mul hq)).div
    (hW.pow 3) (by simpa only [Pi.pow_apply, hW0] using pow_ne_zero 3 hR.ne')
  have hAzimuth := (hs.sub (hp.mul_const cotθ)).div (hs.mul hW)
    (by simp [s, hW0, hR.ne'])
  apply (hMeridian.add hAzimuth).congr_deriv
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
    hW0, s, p, q, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0),
    show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
    pow_one, Nat.cast_ofNat]
  field_simp [hR.ne'] <;> ring

/-- The angular harmonic equation produces the capillary shape-mode multiplier. -/
theorem mullinsSekerka_axisymmetric_mode_curvature (R a b c cotθ «λ» : ℝ) (hR : 0 < R)
    (hMode : c + cotθ * b = -«λ» * a) :
    HasDerivAt (fun t => axisymmetricRadialCurvature
      (R + t * a) (t * b) (t * c) cotθ)
      ((«λ» - 2) * a / R ^ 2) 0 := by
  apply (mullinsSekerka_axisymmetric_curvature_deriv R a b c cotθ hR).congr_deriv
  have h : -(2 * a + b * cotθ + c) = («λ» - 2) * a := by
    linear_combination -hMode
  rw [h]

end Coelestis.Microstructure
