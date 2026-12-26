import Coelestis.RateTheory.RRKMPhaseSpaceVolume

/-!
# Tests for RT-07 · Classical harmonic state counts as phase-space volumes

1. **Known answer (Hamiltonian)**: one oscillator with `μ = 1`, `ν = 1`, at `q = 0`, `p = 2`:
   `H = p²/2 = 2`, so the point lies on the boundary of the region `H ≤ 2`.
2. **Known answer (volume)**: for that oscillator the region `H ≤ 2` is an ellipse with
   semi-axes `2` (momentum) and `1/π` (position), area `π · 2 · (1/π) = 2`; the theorem gives
   `2/(1! · 1) = 2`, and with `h = 1` the phase-space count at `E = 2` is `2`.
3. **Known answer (negative energy)**: the count of one oscillator at `E = −1` is `0`.
4. **Non-vacuity (rate)**: one transition-state oscillator, two reactant oscillators, all masses
   and frequencies `1`, `m = h = 1`, `E₀ = 1`, `E = 2`: every hypothesis of
   `tstMicrocanonicalRate_phaseSpace_eq_kassel` holds and the rate is `(1 − 1/2)¹ = 1/2`.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory.RT07PhaseSpaceTest

open MeasureTheory Set

/-- Test 1: `H(0, 2) = 2` for one oscillator with unit mass and frequency. -/
example : harmonicHamiltonian (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) (fun _ => 0, fun _ => 2) = 2 := by
  simp [harmonicHamiltonian]
  norm_num

/-- Test 2: the region `H ≤ 2` of one unit oscillator has area `2`. -/
example : volume {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
    harmonicHamiltonian (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) z ≤ 2} = 2 := by
  rw [harmonic_phaseVolume _ _ (fun _ => one_pos) (fun _ => one_pos) 2 (by norm_num)]
  norm_num

/-- Test 2 (count): with `h = 1` the phase-space count at `E = 2` is `2`. -/
example : phaseSpaceSumStates 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) 2 = 2 := by
  rw [phaseSpaceSumStates_eq_classical 1 _ _ one_pos (fun _ => one_pos) (fun _ => one_pos) 2
    (by norm_num)]
  simp [classicalSumStates]

/-- Test 3: no phase space below zero energy. -/
example : phaseSpaceSumStates 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1) (-1) = 0 := by
  rw [phaseSpaceSumStates_eq_classical_max one_pos 1 _ _ one_pos (fun _ => one_pos)
    (fun _ => one_pos)]
  simp [classicalSumStates]

/-- Test 4: the TST rate with phase-space counts at `E = 2`, `E₀ = 1` is `1/2`. -/
example : tstMicrocanonicalRate 1 1 1 (phaseSpaceSumStates 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1))
    (deriv (phaseSpaceSumStates 1 (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1))) 2 = 1 / 2 := by
  rw [tstMicrocanonicalRate_phaseSpace_eq_kassel one_pos 1 1 _ _ _ _ 1 one_pos one_pos
    (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) one_pos 2]
  simp [kasselRate]
  norm_num

end Coelestis.RateTheory.RT07PhaseSpaceTest
