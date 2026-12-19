import Coelestis.AMOPhysics.PurcellEnhancement

set_option autoImplicit false

namespace Coelestis.AMOPhysics

-- Both densities can be evaluated independently in the concrete example below.
example : purcellLorentzianDensity (2 * Real.pi) (2 * Real.pi) (Real.pi / 100) =
    200 / Real.pi ^ 2 := by
  unfold purcellLorentzianDensity
  rw [sub_self]
  field_simp [Real.pi_ne_zero]
  ring

example : purcellHomogeneousDensity (2 * Real.pi) 2 2 = 4 / 3 := by
  unfold purcellHomogeneousDensity
  field_simp [Real.pi_ne_zero]
  ring

-- One concrete resonant example with refractive index two, mode volume one and Q = 200.
-- Defining the two rates by the model witnesses both golden-rule hypotheses.
example :
    let K : ℝ := 1 / 1000000
    let cavityRate := K * (1 * purcellLorentzianDensity (2 * Real.pi) (2 * Real.pi)
      (Real.pi / 100) / 1)
    let bulkRate := K * purcellHomogeneousDensity (2 * Real.pi) 2 2
    cavityRate / bulkRate = 150 / Real.pi ^ 2 := by
  dsimp only
  have hQuality : (200 : ℝ) = 2 * Real.pi / (Real.pi / 100) := by
    field_simp [Real.pi_ne_zero]
    ring
  have hWavelength : (2 : ℝ) = 2 * Real.pi * 2 / (2 * Real.pi) := by
    field_simp [Real.pi_ne_zero]
  have h := purcell_enhancement_on_resonance (2 * Real.pi) (2 * Real.pi)
    (Real.pi / 100) 200 1 2 2 2 1 (1 / 1000000) _ _
    (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl hQuality hWavelength rfl rfl
  convert h using 1
  ring

end Coelestis.AMOPhysics
