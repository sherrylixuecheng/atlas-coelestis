import Coelestis.ContinuumMechanics.KolmogorovViscousBalance

namespace Coelestis.ContinuumMechanics

/-- With S₂(r) = r, ν = 1, and ε = 0, the constant third-order profile
has zero corrected flux and satisfies the finite-viscosity formula. -/
example : (6 : ℝ) = 6 * deriv (fun r : ℝ ↦ r) 1 - (4 / 5 : ℝ) * 0 * 1 := by
  simpa only [mul_one] using kolmogorov_viscous_correction (S₂ := fun r ↦ r) (S₃ := fun _ ↦ 6)
    (D₂ := fun _ ↦ 1) (ν := 1) (ε := 0) (R := 2)
    (by norm_num) (fun r _ ↦ hasDerivAt_id r) continuousAt_const
    (by
      intro r _
      convert hasDerivAt_const r (0 : ℝ) using 1 <;> norm_num)
    (r := 1) (by constructor <;> norm_num)

end Coelestis.ContinuumMechanics
