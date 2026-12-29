import Coelestis.AdvancedQuantum.LandauTorusDegeneracy

/-!
# Tests for the Landau degeneracy on the flux-`N` torus (QA-19)

1. **The hypotheses can hold together**: `m = e = B = Lx = 1`, `Ly = 2πħN` satisfies the
   integer-flux condition for every `N`, with all parameters positive.
2. **Known answers**: in the Landau gauge the boundary translation `T_(Lx,0)` carries the phase
   `(eB/ħ) Lx y`, which on the integer-flux torus is `2π N y / Ly`; `T_(0,Ly)` carries none.
   With two flux quanta every level has exactly two states, and with one flux quantum one state;
   the degeneracy per unit area is `eB/h`.
-/

open Complex Constants
open scoped Real

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

/-- Witness: `m = e = B = Lx = 1`, `Ly = 2πħN` satisfy all hypotheses together. -/
example (N : ℕ) (hN : 0 < N) :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 * π * (ℏ : ℝ) * N ∧
      (1 : ℝ) * 1 * (1 * (2 * π * (ℏ : ℝ) * N)) = 2 * π * (ℏ : ℝ) * N := by
  have := ℏ_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  exact ⟨one_pos, by positivity, by ring⟩

/-- Known answer: the Landau-gauge phase of `T_(Lx,0)` on the integer-flux torus is `2πNy/Ly`. -/
example (e B Lx Ly y x : ℝ) (N : ℕ) (hLy : Ly ≠ 0)
    (hFlux : e * B * (Lx * Ly) = 2 * π * (ℏ : ℝ) * N) :
    magneticPhase 0 e B Lx 0 x y = 2 * π * N / Ly * y := by
  have hħ : (ℏ : ℝ) ≠ 0 := ℏ_pos.ne'
  simp only [magneticPhase]
  field_simp
  linear_combination y * hFlux

/-- Known answer: two flux quanta give exactly two states in the third Landau level. -/
example : Module.finrank ℂ (landauCovariantLevelSpace 0 1 1 1
    ({(1, 0), (0, 2 * π * (ℏ : ℝ) * 2)} : Set (ℝ × ℝ)) (fun _ => 1) 3) = 2 := by
  have := ℏ_pos
  exact landau_torus_level_finrank one_pos one_pos one_pos one_pos (by positivity)
    (by push_cast; ring) 3

/-- Known answer: one flux quantum gives a single lowest-level state. -/
example : Module.finrank ℂ (landauCovariantLevelSpace 0 1 1 1
    ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ)) (fun _ => 1) 0) = 1 := by
  have := ℏ_pos
  exact landau_torus_lowest_finrank one_pos one_pos one_pos one_pos (by positivity)
    (by push_cast; ring)

/-- Known answer: on the one-flux-quantum torus the degeneracy per unit area is `eB/h = 1/(2πħ)`. -/
example (n : ℕ) : (Module.finrank ℂ (landauCovariantLevelSpace 0 1 1 1
    ({(1, 0), (0, 2 * π * (ℏ : ℝ))} : Set (ℝ × ℝ)) (fun _ => 1) n) : ℝ) /
      (1 * (2 * π * (ℏ : ℝ))) = 1 * 1 / (2 * π * (ℏ : ℝ)) := by
  have := ℏ_pos
  exact landau_torus_degeneracy (N := 1) one_pos one_pos one_pos one_pos (by positivity)
    (by push_cast; ring) n

end Coelestis.AdvancedQuantum.Test
