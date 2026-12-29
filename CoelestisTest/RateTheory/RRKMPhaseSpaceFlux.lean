import Coelestis.RateTheory.RRKMPhaseSpaceFlux

/-!
# Tests for RT-07 · The RRKM flux from a phase-space integral over the transition state

1. **Known answer (count)**: for one oscillator with unit mass and frequency and `h = 1`,
   `phaseSpaceCount` of its Hamiltonian at `ε = 2` is the ellipse area `2`.
2. **Known answer (below the well)**: the count of that oscillator at `ε = −1` is `0`.
3. **Known answer (flux)**: with `m = h = 1`, `E₀ = 1` and one unit transition-state oscillator,
   `N‡(x) = x` for `x ≥ 0`, so the phase-space flux at `E = 3` is `∫₀² x dx = 2`; at threshold
   `E = 1` it is `0`.
4. **Non-vacuity (general rate theorem)**: the unit harmonic transition state meets every
   hypothesis of `tsPhaseSpaceRate_eq_rrkmRate` (measurable, nonnegative, finite volumes,
   continuous count).
5. **Non-vacuity (Kassel)**: one transition-state and two reactant oscillators, all masses and
   frequencies `1`, `m = h = 1`, `E₀ = 1`, `E = 2`: the rate is `(1 − 1/2)¹ = 1/2`.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory.RT07PhaseSpaceFluxTest

open MeasureTheory Set

/-- The unit one-oscillator Hamiltonian. -/
noncomputable abbrev H1 : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
  harmonicHamiltonian (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1)

private theorem H1_measurable : Measurable H1 := by
  unfold H1 harmonicHamiltonian
  fun_prop

private theorem H1_nonneg : ∀ z, 0 ≤ H1 z := by
  intro z
  unfold H1 harmonicHamiltonian
  refine Finset.sum_nonneg fun i _ => ?_
  positivity

private theorem H1_fin : ∀ ε, volume {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | H1 z ≤ ε} ≠ ⊤ := by
  intro ε
  have hsub : {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | H1 z ≤ ε} ⊆
      {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | H1 z ≤ max ε 0} :=
    fun z hz => le_trans (show H1 z ≤ ε from hz) (le_max_left ε 0)
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [harmonic_phaseVolume _ _ (fun _ => one_pos) (fun _ => one_pos) _ (le_max_right ε 0)]
  exact ENNReal.ofReal_ne_top

private theorem H1_count : phaseSpaceCount 1 H1 = fun ε => max ε 0 := by
  rw [← phaseSpaceSumStates_eq_phaseSpaceCount,
    phaseSpaceSumStates_eq_classical_max one_pos 1 _ _ one_pos (fun _ => one_pos)
      (fun _ => one_pos)]
  funext ε
  simp [classicalSumStates]

/-- Test 1: the count at `ε = 2` is `2`. -/
example : phaseSpaceCount 1 H1 2 = 2 := by
  rw [H1_count]; norm_num

/-- Test 2: the count at `ε = −1` is `0`. -/
example : phaseSpaceCount 1 H1 (-1) = 0 :=
  phaseSpaceCount_of_neg 1 H1 H1_nonneg (-1) (by norm_num)

/-- Test 3: the phase-space flux at `E = 3` is `2`. -/
example : tsPhaseSpaceFlux 1 1 1 H1 3 = 2 := by
  rw [tsPhaseSpaceFlux_eq_tstCumulativeFlux 1 1 1 one_pos one_pos H1 H1_measurable H1_fin,
    tstCumulativeFlux_eq 1 1 1 one_pos _ (phaseSpaceCount_of_neg 1 H1 H1_nonneg), H1_count]
  have hcongr : ∫ x in (0 : ℝ)..(3 - 1), max x 0 = ∫ x in (0 : ℝ)..(3 - 1), x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    exact max_eq_left hx.1
  rw [hcongr, integral_id]
  norm_num

/-- Test 3 (threshold): the phase-space flux at `E = E₀ = 1` is `0`. -/
example : tsPhaseSpaceFlux 1 1 1 H1 1 = 0 := by
  rw [tsPhaseSpaceFlux_eq_tstCumulativeFlux 1 1 1 one_pos one_pos H1 H1_measurable H1_fin,
    tstCumulativeFlux_eq 1 1 1 one_pos _ (phaseSpaceCount_of_neg 1 H1 H1_nonneg)]
  simp

/-- Test 4: the general rate theorem applies to the unit harmonic transition state; the rate
at `E = 2` with unit reactant density is `1`. -/
example : tsPhaseSpaceRate 1 1 1 H1 (fun _ => 1) 2 = 1 := by
  rw [tsPhaseSpaceRate_eq_rrkmRate 1 1 1 one_pos one_pos H1 H1_measurable H1_nonneg H1_fin
    _ 2 (by rw [H1_count]; fun_prop)]
  simp [rrkmRate, H1_count]
  norm_num

/-- Test 5: the Kassel rate from phase-space Hamiltonians at `E = 2`, `E₀ = 1` is `1/2`. -/
example : tsPhaseSpaceRate 1 1 1 (harmonicHamiltonian (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1))
    (deriv (phaseSpaceSumStates 1 (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1))) 2 = 1 / 2 := by
  rw [tsPhaseSpaceRate_harmonic_eq_kassel one_pos 1 1 _ _ _ _ 1 one_pos one_pos
    (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) one_pos 2]
  simp [kasselRate]
  norm_num

end Coelestis.RateTheory.RT07PhaseSpaceFluxTest
