import Coelestis.Elasticity.HertzGaussianPressureLimit

/-!
# EA-22 · Regularization of the square-root Hertz pressure

Check the Gaussian synthesis limit for load 4, effective contact radius 1 and
effective modulus 3. For the selected constituent (λ = μ = 1), the surface
coefficient is 3/(8π).
-/

set_option autoImplicit false

open Real MeasureTheory Filter Coelestis.Elasticity ContinuumMechanics.Contact
open scoped Topology

example (x : ℂ) :
    Tendsto (fun c : ℝ =>
      boussinesqInwardSuperposition 1 1
        (hertzGaussianPressure c
          (fun y => hertzPressure (maxPressure 4 1 3) (contactRadius 4 1 3) (y.re, y.im))) x 0)
      atTop (𝓝 (Complex.ofReal
        (3 / (8 * π) * hertzSurfacePotential (maxPressure 4 1 3) (contactRadius 4 1 3) x))) := by
  have h := hertz_pressure_surface_superposition_limit
    (F := 4) (R := 1) (Eeff := 3) (lam := 1) (μ := 1) (E := 5 / 2) (ν := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x
  have hCoeff : (1 - (1 / 4 : ℝ) ^ 2) / (π * (5 / 2)) = 3 / (8 * π) := by
    field_simp [pi_ne_zero] <;> ring
  simpa only [hCoeff] using h
