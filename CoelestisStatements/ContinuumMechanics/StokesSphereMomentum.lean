import Mathlib

/-!
# Exterior Stokes momentum for the classical sphere profiles (FL-06)

Write the velocity as A(r)e + B(r)(e·x)x and pressure as p(r)(e·x).
The supplied Cartesian radial-jet formulas reduce the divergence and the
two independent momentum coefficients to scalar equations. Direct
differentiation verifies those equations for the classical exterior
profiles and recovers the no-slip velocity and surface pressure
coefficient. This does not derive the exterior profiles from uniqueness
or construct their Cartesian radial jets.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Radial coefficient of the incident-stream direction. -/
noncomputable def stokesSphereA (a U r : ℝ) : ℝ :=
  U - (3 * a * U / 4) * r ^ (-1 : ℤ) - (a ^ 3 * U / 4) * r ^ (-3 : ℤ)

/-- Radial coefficient of the velocity along the position vector. -/
noncomputable def stokesSphereB (a U r : ℝ) : ℝ :=
  -(3 * a * U / 4) * r ^ (-3 : ℤ) + (3 * a ^ 3 * U / 4) * r ^ (-5 : ℤ)

/-- Radial coefficient of pressure excess, to be multiplied by the axial coordinate. -/
noncomputable def stokesSpherePressure (a μ U r : ℝ) : ℝ :=
  -(3 * μ * a * U / 2) * r ^ (-3 : ℤ)

private theorem stokes_power_deriv (n : ℤ) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun x => x ^ n) ((n : ℝ) * r ^ (n - 1)) r :=
  hasDerivAt_zpow n r (Or.inl hr)

/-- The classical coefficients obey all three radial divergence/momentum equations. -/
theorem stokes_sphere_radial_momentum (a μ U r : ℝ) (hr : 0 < r) :
    let A := stokesSphereA a U
    let B := stokesSphereB a U
    let p := stokesSpherePressure a μ U
    deriv A r / r + r * deriv B r + 4 * B r = 0 ∧
    μ * (deriv (deriv A) r + 2 * deriv A r / r + 2 * B r) = p r ∧
    μ * (deriv (deriv B) r + 6 * deriv B r / r) = deriv p r / r := by
  dsimp only
  let c : ℝ := 3 * a * U / 4
  let d : ℝ := a ^ 3 * U / 4
  have hA (x : ℝ) (hx : x ≠ 0) : HasDerivAt (stokesSphereA a U)
      (c * x ^ (-2 : ℤ) + 3 * d * x ^ (-4 : ℤ)) x := by
    have hh := (hasDerivAt_const x U).sub ((stokes_power_deriv (-1) x hx).const_mul c)
    apply (hh.sub ((stokes_power_deriv (-3) x hx).const_mul d)).congr_deriv
    norm_num [Int.cast_neg] <;> ring
  have hB (x : ℝ) (hx : x ≠ 0) : HasDerivAt (stokesSphereB a U)
      (3 * c * x ^ (-4 : ℤ) - 15 * d * x ^ (-6 : ℤ)) x := by
    have hh := ((stokes_power_deriv (-3) x hx).const_mul (-c)).add
      ((stokes_power_deriv (-5) x hx).const_mul (3 * d))
    convert hh using 1
    · funext y
      simp only [stokesSphereB, c, d, Pi.add_apply]
      ring
    · norm_num [Int.cast_neg] <;> ring
  have hp : HasDerivAt (stokesSpherePressure a μ U)
      ((9 * μ * a * U / 2) * r ^ (-4 : ℤ)) r := by
    apply ((stokes_power_deriv (-3) r hr.ne').const_mul (-(3 * μ * a * U / 2))).congr_deriv
    norm_num [Int.cast_neg] <;> ring
  have hAev : deriv (stokesSphereA a U) =ᶠ[nhds r]
      fun x => c * x ^ (-2 : ℤ) + 3 * d * x ^ (-4 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with x hx
    exact (hA x hx).deriv
  have hBev : deriv (stokesSphereB a U) =ᶠ[nhds r]
      fun x => 3 * c * x ^ (-4 : ℤ) - 15 * d * x ^ (-6 : ℤ) := by
    filter_upwards [isOpen_ne.mem_nhds hr.ne'] with x hx
    exact (hB x hx).deriv
  have hAA := ((stokes_power_deriv (-2) r hr.ne').const_mul c).add
    ((stokes_power_deriv (-4) r hr.ne').const_mul (3 * d))
  have hBB := ((stokes_power_deriv (-4) r hr.ne').const_mul (3 * c)).sub
    ((stokes_power_deriv (-6) r hr.ne').const_mul (15 * d))
  change HasDerivAt (fun x => c * x ^ (-2 : ℤ) + 3 * d * x ^ (-4 : ℤ)) _ r at hAA
  change HasDerivAt (fun x => 3 * c * x ^ (-4 : ℤ) - 15 * d * x ^ (-6 : ℤ)) _ r at hBB
  rw [hAev.deriv_eq, hBev.deriv_eq, hAA.deriv, hBB.deriv, (hA r hr.ne').deriv,
    (hB r hr.ne').deriv, hp.deriv]
  simp only [stokesSphereB, stokesSpherePressure, c, d]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [zpow_neg] <;> field_simp [hr.ne'] <;> ring

/-- The exterior velocity is zero at the wall and the pressure gives the classical drag profile. -/
theorem stokes_sphere_wall_momentum (a μ U : ℝ) (ha : 0 < a) :
    stokesSphereA a U a = 0 ∧ stokesSphereB a U a = 0 ∧
      stokesSpherePressure a μ U a * a = -(3 * μ * U / (2 * a)) := by
  simp only [stokesSphereA, stokesSphereB, stokesSpherePressure]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [zpow_neg] <;> field_simp [ha.ne'] <;> ring

end Coelestis.ContinuumMechanics
