import Coelestis.SoftMatter.HelfrichConformalTorus

/-! PS-20 tests for a constant conformal metric and nonzero local curvature. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory Set

example : helfrichConformalGaussian 0 0 0 1 2 = -3 := by
  norm_num [helfrichConformalGaussian]

example :
    (∫ _z : ℝ × ℝ, (1 : ℝ) * (helfrichConformalGaussian 0 0 0 0 0 *
      Real.exp (2 * 0)) ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Ioc (0 : ℝ) 1)))) = 0 := by
  exact helfrich_periodic_conformal_gaussian_energy
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    0 1 0 1 1 zero_le_one zero_le_one continuous_const continuous_const
    (fun x _ => hasDerivAt_const x (0 : ℝ))
    (fun _ y => hasDerivAt_const y (0 : ℝ)) (fun _ => rfl) (fun _ => rfl)

/-! ### A curved periodic witness

Conformal factor `u(x, y) = sin(2πx)` on the unit square torus, so `p = ∂ₓu = 2π cos(2πx)`
(periodic in `x`), `dp = ∂ₓp = −4π² sin(2πx)`, `q = dq = 0`. The area-weighted Gaussian density
`−dp − dq = 4π² sin(2πx)` is non-zero, yet its total over the cell vanishes. -/

private theorem conformal_p_deriv (x : ℝ) :
    HasDerivAt (fun s : ℝ => 2 * Real.pi * Real.cos (2 * Real.pi * s))
      (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x)) x := by
  have h := (((hasDerivAt_id x).const_mul (2 * Real.pi)).cos).const_mul (2 * Real.pi)
  convert h using 1
  · funext s; simp
  · simp; ring

/-- Known answer: at `x = 1/4` the area-weighted Gaussian density is `4π²`. -/
example : helfrichConformalGaussian (Real.sin (2 * Real.pi * (1 / 4)))
      (2 * Real.pi * Real.cos (2 * Real.pi * (1 / 4)))
      0 (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * (1 / 4))) 0 *
      Real.exp (2 * Real.sin (2 * Real.pi * (1 / 4))) = 4 * Real.pi ^ 2 := by
  rw [helfrich_conformal_gaussian_density]
  have : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  rw [this, Real.sin_pi_div_two]; ring

/-- Headline on the curved torus: the total Gaussian energy is zero although the density is not. -/
example (κbar : ℝ) :
    (∫ z : ℝ × ℝ, κbar * (helfrichConformalGaussian (Real.sin (2 * Real.pi * z.1))
      (2 * Real.pi * Real.cos (2 * Real.pi * z.1)) 0
      (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * z.1)) 0 *
      Real.exp (2 * Real.sin (2 * Real.pi * z.1))) ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Ioc (0 : ℝ) 1)))) = 0 :=
  helfrich_periodic_conformal_gaussian_energy
    (fun z => Real.sin (2 * Real.pi * z.1)) (fun z => 2 * Real.pi * Real.cos (2 * Real.pi * z.1))
    (fun _ => 0) (fun z => -(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * z.1)) (fun _ => 0)
    0 1 0 1 κbar zero_le_one zero_le_one (by fun_prop) continuous_const
    (fun x _ => conformal_p_deriv x) (fun _ y => hasDerivAt_const y (0 : ℝ))
    (fun _ => by simp) (fun _ => rfl)

end Coelestis.SoftMatter
