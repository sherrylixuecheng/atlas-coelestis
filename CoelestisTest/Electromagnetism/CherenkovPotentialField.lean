import Coelestis.Electromagnetism.CherenkovPotentialField

/-! EL-44 · Tests for the vector-potential form of the Cherenkov Green field: a nonzero
bump test function satisfies the hypotheses of the weak Helmholtz equation, the observer
distance has a known value, a zero-length track has zero potential, the potential sphere
power gives the known Frank–Tamm value (3/4) q²/(4π) at μ = ω = v = c = 1, n = 2, and a
neutral track radiates nothing. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism Filter
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Witness: a smooth bump test function meets the hypotheses of the weak vector Helmholtz
equation, which then holds for the axial component. -/
example (q μ ω κ v T : ℝ) :
    let χ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
    (∫ x : E3, cherenkovTrackVectorPotential q μ ω κ v T x 2 *
      (coordLaplacian3 (fun y => ((χ y : ℝ) : ℂ)) x + (κ : ℂ) ^ 2 * ((χ x : ℝ) : ℂ))) =
      -((μ : ℂ) * cherenkovTrackCurrentPairing q v T ω (fun y => ((χ y : ℝ) : ℂ)) 2) := by
  intro χ
  exact cherenkov_track_vector_potential_weak_helmholtz q μ ω κ v T _
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero) 2

/-- Known answer: the observer at radius 3 in the equatorial direction (u = 0) is at
distance 3 from the origin. -/
example : ‖cherenkovObserver 3 0 - (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)‖ = 3 := by
  rw [cherenkov_observer_dist 3 0 0 (by norm_num), cherenkovTrackDistance]
  rw [show ((3 : ℝ) - 0 * 0) ^ 2 + (1 - 0 ^ 2) * 0 ^ 2 = 3 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Known answer: a track of zero duration has zero vector potential. -/
example (q μ ω κ v : ℝ) (x : E3) : cherenkovTrackVectorPotential q μ ω κ v 0 x = 0 := by
  funext i
  fin_cases i <;> simp [cherenkovTrackVectorPotential, cherenkovTrackGreenPotential]

/-- Known answer: with μ = ω = v = c = 1 and n = 2 the iterated limit of the potential
sphere power per unit length is (3/4) q²/(4π). -/
example (q : ℝ) :
    Tendsto (fun T => limUnder atTop
        (fun R => cherenkovPotentialSpherePower q 1 1 (2 * 1 / 1) 1 T R / (2 * 1 * T)))
      atTop (𝓝 (3 / 4 * (q ^ 2 / (4 * Real.pi)))) := by
  have h := frankTamm_of_potential_sphere_power_above_threshold q 1 1 1 1 2
    one_pos one_pos one_pos one_pos two_pos (by norm_num)
  convert h using 2
  unfold frankTamm
  ring

/-- Known answer: a neutral track radiates no power through any sphere. -/
example (μ ω κ v T R : ℝ) : cherenkovPotentialSpherePower 0 μ ω κ v T R = 0 := by
  rw [cherenkovPotentialSpherePower_eq]
  unfold cherenkovGreenSpherePower
  simp_rw [cherenkov_green_poynting_eq]
  simp

end CoelestisTest.Electromagnetism
