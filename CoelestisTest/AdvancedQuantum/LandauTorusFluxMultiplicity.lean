import Coelestis.AdvancedQuantum.LandauTorusFluxMultiplicity

/-! Tests for the torus Landau flux-multiplicity model (QA-19 supplement). -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- Witness of the center shift: `N = 3` flux quanta, `κ = 1`, `Ly = 2π`,
`Lx = 3` satisfy `κ Ly ≠ 0` and the flux condition `κ Ly Lx = 2π N`;
mode `j = 2` moves by one horizontal circumference. -/
example :
    2 * Real.pi * (((2 : ℤ) : ℝ) + ((3 : ℕ) : ℝ)) / (1 * (2 * Real.pi)) =
      2 * Real.pi * ((2 : ℤ) : ℝ) / (1 * (2 * Real.pi)) + 3 :=
  landau_torus_center_shift 3 2 1 3 (2 * Real.pi)
    (by positivity) (by push_cast; ring)

/-- Known answer: the alternating sequence `(-1)^j` is 2-periodic, hence a
matching coefficient vector for `N = 2`. -/
example : (fun j : ℤ => ((-1 : ℂ) ^ j)) ∈ landauTorusCoefficients 2 := by
  intro j
  change (-1 : ℂ) ^ (j + ((2 : ℕ) : ℤ)) = (-1 : ℂ) ^ j
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  norm_num

/-- Known answer: the linear ramp `a j = j` is not 2-periodic, so it is not a
matching coefficient vector. -/
example : (fun j : ℤ => (j : ℂ)) ∉ landauTorusCoefficients 2 := by
  intro hMem
  have h0 := hMem 0
  norm_num at h0

/-- Known answer: three flux quanta give three independent coefficients. -/
example : Module.finrank ℂ (landauTorusCoefficients 3) = 3 :=
  landau_torus_flux_multiplicity 3

end Coelestis.AdvancedQuantum
