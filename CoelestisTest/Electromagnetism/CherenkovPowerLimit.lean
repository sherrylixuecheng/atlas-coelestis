import Coelestis.Electromagnetism.CherenkovPowerLimit

/-! EL-44 · Tests for the sphere-power limit: the headline hypotheses hold together
(μ = ω = v = c = 1, n = 2, above threshold), the iterated limit then has the known
value (3/4) q²/(4π), the flux closed form on a known field, and a vanishing sphere
power for zero charge. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Filter Matrix
open scoped Topology Matrix

/-- Arithmetic check only (uses no project definition or theorem): the numeric side
conditions, including the threshold c < v n, for μ = ω = v = c = 1 and n = 2. The next example
is the real witness: it applies the headline theorem with these values. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
    (1 : ℝ) < 1 * 2 := by norm_num

/-- Known answer: with μ = ω = v = c = 1 and n = 2 the iterated limit of the
Green sphere power per unit length is (3/4) q²/(4π). -/
example (q : ℝ) :
    Tendsto (fun T => limUnder atTop
        (fun R => cherenkovGreenSpherePower q 1 1 (2 * 1 / 1) 1 T R / (2 * 1 * T)))
      atTop (𝓝 (3 / 4 * (q ^ 2 / (4 * Real.pi)))) := by
  have h := frankTamm_of_green_sphere_power_above_threshold q 1 1 1 1 2
    one_pos one_pos one_pos one_pos two_pos (by norm_num)
  convert h using 2
  unfold frankTamm
  ring

/-- Known answer: a unit transverse field along n = e₁ (u = 0, sin θ = 1) with unit
admittance carries unit flux. -/
example : (![((1 : ℝ) : ℂ), 0, ((0 : ℝ) : ℂ)] ⬝ᵥ (((1 : ℂ) • ![-((0 : ℝ) : ℂ), 0, ((1 : ℝ) : ℂ)]) ⨯₃
      fun i => star ((((1 : ℝ) : ℂ) • (![((1 : ℝ) : ℂ), 0, ((0 : ℝ) : ℂ)] ⨯₃
        ((1 : ℂ) • ![-((0 : ℝ) : ℂ), 0, ((1 : ℝ) : ℂ)]))) i))).re = 1 := by
  rw [cherenkov_poynting_of_scalar]
  norm_num

/-- Known answer: the polar sine at u = 0 is 1. -/
example : cherenkovPolarSine 0 = 1 := by
  simp [cherenkovPolarSine]

/-- Known answer: a neutral track radiates no power through any sphere. -/
example (μ ω κ v T R : ℝ) : cherenkovGreenSpherePower 0 μ ω κ v T R = 0 := by
  unfold cherenkovGreenSpherePower
  simp_rw [cherenkov_green_poynting_eq]
  simp

end CoelestisTest.Electromagnetism
