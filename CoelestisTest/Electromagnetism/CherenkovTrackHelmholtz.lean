import Coelestis.Electromagnetism.CherenkovTrackHelmholtz

/-! EL-44 tests for the finite-track weak Helmholtz equation. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A stationary track at zero Fourier frequency pairs with a bump of central value one. -/
example :
    let χ : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
    let φ : E3 → ℂ := fun x => (χ x : ℂ)
    (∫ x : E3, cherenkovTrackGreenPotential 1 0 1 0 x *
      (coordLaplacian3 φ x + (1 : ℂ)^2 * φ x)) = -2 := by
  dsimp only
  let χ : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : E3 → ℂ := fun x => (χ x : ℂ)
  change (∫ x : E3, cherenkovTrackGreenPotential 1 0 1 0 x *
    (coordLaplacian3 φ x + (1 : ℂ)^2 * φ x)) = -2
  have hSmooth : ContDiff ℝ 2 φ := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hSupport : HasCompactSupport φ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ, Metric.mem_closedBall])
  have hPair := cherenkov_track_green_weak_helmholtz 1 0 1 0 φ hSmooth hSupport
  simp only [Complex.ofReal_one] at hPair
  refine hPair.trans ?_
  norm_num [cherenkovAxialPosition, φ, hχ, intervalIntegral.integral_const]

-- The outgoing potential vanishes for a track of zero duration.
example (ω κ v : ℝ) (x : E3) : cherenkovTrackGreenPotential 0 ω κ v x = 0 := by
  simp [cherenkovTrackGreenPotential]

end Coelestis.Electromagnetism
