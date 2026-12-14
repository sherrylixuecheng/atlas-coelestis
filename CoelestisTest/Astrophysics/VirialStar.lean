import Coelestis.Astrophysics.VirialStar

/-!
# Tests for AC-13 · Hydrostatic equilibrium and the virial theorem for a star

Non-vacuity: the uniform-density star (any `G`, `ρ₀`, `R > 0`) and the `n = 1` polytrope built from
AC-01's `sinc` solution satisfy `IsHydrostaticStar`, and the virial theorem is instantiated on both.
Known answers: for `G = ρ₀ = R = 1` the mass is `4π/3` and `Ω = −16π²/15`, so `K = 8π²/15`.
The structure is not trivially satisfied: raising the uniform pressure by `1` breaks `P(R) = 0`.
-/

namespace Coelestis.Astrophysics.Test

open Real Coelestis.Astrophysics

/-- The uniform-density star with `G = ρ₀ = R = 1` is a hydrostatic star. -/
example : IsHydrostaticStar 1 1 (fun _ => 1) (uniformPressure 1 1 1) (uniformMass 1) :=
  (uniformStar one_pos).1

/-- Virial theorem on the uniform star with `G = 2`, `ρ₀ = 3`, `R = 5`. -/
example : 2 * monatomicThermalEnergy 5 (uniformPressure 2 5 3) +
    gravitationalEnergy 2 5 (fun _ => 3) (uniformMass 3) = 0 :=
  (uniformStar (by norm_num : (0 : ℝ) < 5)).1.virial

/-- Known answers for `G = ρ₀ = R = 1`: `M = 4π/3`, `Ω = −16π²/15`, `K = 8π²/15`. -/
example : uniformMass 1 1 = 4 * π / 3 ∧
    gravitationalEnergy 1 1 (fun _ => 1) (uniformMass 1) = -(16 * π ^ 2 / 15) ∧
    monatomicThermalEnergy 1 (uniformPressure 1 1 1) = 8 * π ^ 2 / 15 := by
  have hΩ := (uniformStar (G := 1) (ρ₀ := 1) one_pos).2
  have hvir := (uniformStar (G := 1) (ρ₀ := 1) one_pos).1.virial
  have hM : uniformMass 1 1 = 4 * π / 3 := by norm_num [uniformMass]
  rw [hM] at hΩ
  refine ⟨hM, by rw [hΩ]; ring, ?_⟩
  rw [hΩ] at hvir
  linarith

/-- The `n = 1` polytrope from `θ₁ = sinc` (AC-01), with `a = 1`, `ρ_c = 1`, `G = 1`,
`P_c = 2π`, radius `π`, is a hydrostatic star, so the virial theorem applies to it. -/
example :
    2 * monatomicThermalEnergy (1 * π) (fun r => 2 * π * sinc (r / 1) ^ (1 + 1)) +
      gravitationalEnergy 1 (1 * π) (fun r => 1 * sinc (r / 1) ^ 1)
        (fun r => -(4 * π * 1 ^ 3 * 1 * ((r / 1) ^ 2 * deriv sinc (r / 1)))) = 0 :=
  (sinc_isLaneEmdenSolution.isHydrostaticStar one_pos pi_pos sinc_surface.1
    (by push_cast; ring)).virial

/-- Raising the uniform pressure by `1` gives `P(R) = 1 ≠ 0`, so it is not a hydrostatic star. -/
example : ¬ IsHydrostaticStar 1 1 (fun _ => 1) (fun r => uniformPressure 1 1 1 r + 1)
    (uniformMass 1) := by
  intro hStar
  have h := hStar.pressure_surface
  norm_num [uniformPressure] at h

end Coelestis.Astrophysics.Test
