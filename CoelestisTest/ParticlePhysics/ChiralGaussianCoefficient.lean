import Coelestis.ParticlePhysics.ChiralGaussianCoefficient

open Coelestis.ParticlePhysics

example : chiralFreeHeatDensity 2 = 1 / (64 * Real.pi ^ 2) := by
  rw [chiral_free_heat_density 2 (by norm_num)]
  congr 1
  ring

/-- Generic field strength (1, 2, 3, 4, 5, 6): the pseudoscalar F·F̃ combination is
1·6 − 2·5 + 3·4 = 8, so the regulated quadratic coefficient is −8i/(4π²) = −2i/π². -/
example :
    (↑((chiralFreeHeatDensity 1 * ((1 : ℝ) ^ 2 / 2) : ℝ)) : ℂ) *
        chiralSpinTrace (fieldStrengthClifford 1 2 3 4 5 6 ^ 2) =
      -2 * Complex.I / (Real.pi : ℂ) ^ 2 := by
  rw [chiral_quadratic_gaussian_coefficient 1 one_pos 1 2 3 4 5 6]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Independent cross-check at t = 2, computed from the Gaussian density and the
spin-trace known answer −8i for f₀₁ = f₂₃ = 1 rather than from the coefficient
theorem: 1/(64π²) · (t²/2 = 2) · (−8i) = −i/(4π²), the value the theorem asserts. -/
example :
    (↑((chiralFreeHeatDensity 2 * ((2 : ℝ) ^ 2 / 2) : ℝ)) : ℂ) *
        chiralSpinTrace (fieldStrengthClifford 1 0 0 0 0 1 ^ 2) =
      -Complex.I / (4 * (Real.pi : ℂ) ^ 2) := by
  rw [chiral_free_heat_density 2 (by norm_num), chiralSpinTrace_fieldStrength_sq]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring
