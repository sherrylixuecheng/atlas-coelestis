import Coelestis.RateTheory.RRKMFluxDerivation

/-!
# Tests for RT-07 · RRKM formula from the microcanonical TST flux

1. **Non-vacuity (quantum step count)**: a transition state with a single level at zero energy,
   `N‡ = 1` on `[0, ∞)` and `0` below. It is monotone, vanishes at negative energies and is
   continuous away from `0`.
2. **Known answer (cumulative flux)**: for this count, `Φ(E) = (E − E₀)/h` above threshold:
   with `m = h = 1`, `E₀ = 0`, `E = 3`, `Φ = 3`.
3. **Known answer (rate)**: with `ρ ≡ 1`, `h = 1`, `E₀ = 0`, the TST rate at `E = 2` is
   `N‡(2)/(h ρ) = 1`.
4. **Known answer (classical)**: one transition-state oscillator, two reactant oscillators,
   unit frequencies, `E₀ = 1`, `E = 2`: the TST rate is the Kassel value `(1 − 1/2)¹ = 1/2`.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory.RT07FluxTest

open MeasureTheory Set

/-- A single transition-state level at zero energy. -/
private noncomputable def stepCount (ε : ℝ) : ℝ := if ε < 0 then 0 else 1

private theorem stepCount_mono : Monotone stepCount := by
  intro x y hxy
  unfold stepCount
  split_ifs with h1 h2 h2
  · exact le_rfl
  · norm_num
  · exact absurd (lt_of_le_of_lt hxy h2) h1
  · exact le_rfl

private theorem stepCount_zero : ∀ x, x < 0 → stepCount x = 0 := by
  intro x hx
  simp [stepCount, hx]

private theorem stepCount_contAt (x : ℝ) (hx : 0 < x) : ContinuousAt stepCount x := by
  have hev : stepCount =ᶠ[nhds x] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [stepCount, not_lt.mpr hy.le]
  exact (continuousAt_congr hev).2 continuousAt_const

/-- Test 2: `Φ(3) = 3` for `m = h = 1`, `E₀ = 0`. -/
example : tstCumulativeFlux 1 1 0 stepCount 3 = 3 := by
  rw [tstCumulativeFlux_eq 1 1 0 one_pos stepCount stepCount_zero 3]
  have h : ∫ x in (0 : ℝ)..(3 - 0), stepCount x = ∫ x in (0 : ℝ)..(3 - 0), (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hae] with x hx hmem
    rw [uIoc_of_le (by norm_num)] at hmem
    simp [stepCount, not_lt.mpr hmem.1.le]
  rw [h]
  simp

/-- Tests 1 and 3: every hypothesis holds at `E = 2`, and the rate is `1`. -/
example : tstMicrocanonicalRate 1 1 0 stepCount (fun _ => 1) 2 = 1 := by
  rw [tstMicrocanonicalRate_eq_rrkmRate 1 1 0 one_pos stepCount (fun _ => 1) stepCount_mono
    stepCount_zero 2 (stepCount_contAt _ (by norm_num))]
  norm_num [rrkmRate, stepCount]

/-- Test 4: classical TST with one transition-state and two reactant oscillators. -/
example : tstMicrocanonicalRate 1 1 1 (fun ε => classicalSumStates 1 (fun _ : Fin 1 => 1) (max ε 0))
    (classicalDensity 1 (fun _ : Fin 2 => 1)) 2 = 1 / 2 := by
  rw [tstMicrocanonicalRate_classical_eq_kassel one_pos 1 1 (fun _ => 1) (fun _ => 1) 1
    one_pos one_pos (fun _ => one_pos) (fun _ => one_pos) one_pos 2]
  norm_num [kasselRate]

end Coelestis.RateTheory.RT07FluxTest
