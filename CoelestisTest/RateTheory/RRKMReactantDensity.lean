import Coelestis.RateTheory.RRKMReactantDensity

/-!
# Tests for RT-07 · The RRKM rate with the reactant density as the derivative of a phase-space volume

1. **Known answer (reactant volume derivative)**: for two reactant oscillators with unit masses
   and frequencies and `h = 1`, the derivative of `ε ↦ vol{H_A ≤ ε}` at `E = 2` is
   `ε²/2 ↦ ε`, i.e. `2`.
2. **Non-vacuity and known answer (general theorem)**: one unit transition-state oscillator and
   that reactant, `m = h = 1`, `E₀ = 1`, `E = 2`: every hypothesis of
   `tsPhaseSpaceRate_reactantVolume_eq` holds together, and the rate is
   `vol{H‡ ≤ 1} / (1 · 2) = 1/2`.
3. **Known answer (threshold)**: the same data at `E = 1 = E₀` give rate `0`, with the
   differentiability hypothesis vacuous there.
4. **Known answer (Kassel special case)**: `tsPhaseSpaceRate_harmonic_eq_kassel_of_reactantVolume`
   at the same data gives `(1 − 1/2)¹ = 1/2`, matching test 2.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory.RT07ReactantDensityTest

open MeasureTheory Set

/-- The unit one-oscillator Hamiltonian (transition state). -/
noncomputable abbrev H1 : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
  harmonicHamiltonian (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 1)

/-- The unit two-oscillator Hamiltonian (reactant). -/
noncomputable abbrev H2 : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ :=
  harmonicHamiltonian (fun _ : Fin 2 => (1 : ℝ)) (fun _ => 1)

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

/-- Test 1: the reactant volume of two unit oscillators has derivative `2` at `E = 2`. -/
theorem H2_volume_hasDerivAt :
    HasDerivAt (fun ε => (volume {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | H2 z ≤ ε}).toReal) 2 2 :=
  (harmonic_reactantVolume_hasDerivAt (n := 1) 1 (fun _ => 1) (fun _ => 1) one_pos
    (fun _ => one_pos) (fun _ => one_pos) 2 two_pos).congr_deriv
    (by norm_num [classicalDensity])

/-- Test 2: the general theorem applies, and the rate at `E = 2`, `E₀ = 1` is `1/2`. -/
example : tsPhaseSpaceRate 1 1 1 H1 (deriv (phaseSpaceCount 1 H2)) 2 = 1 / 2 := by
  rw [tsPhaseSpaceRate_reactantVolume_eq 1 1 1 one_pos one_pos H1 H1_measurable H1_nonneg H1_fin
    H2 2 2 (by rw [H1_count]; fun_prop) (fun _ => H2_volume_hasDerivAt)]
  have hc : (volume {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | H1 z ≤ (2 : ℝ) - 1}).toReal / (1 : ℝ) ^ 1
      = 1 := by
    change phaseSpaceCount 1 H1 (2 - 1) = 1
    rw [H1_count]
    norm_num
  rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) ≤ 1), hc]
  norm_num

/-- Test 3: at threshold `E = E₀ = 1` the rate is `0`; the differentiability hypothesis is not
needed there. -/
example : tsPhaseSpaceRate 1 1 1 H1 (deriv (phaseSpaceCount 1 H2)) 1 = 0 := by
  rw [tsPhaseSpaceRate_reactantVolume_eq 1 1 1 one_pos one_pos H1 H1_measurable H1_nonneg H1_fin
    H2 1 0 (by rw [H1_count]; fun_prop) (fun hlt => absurd hlt (lt_irrefl 1))]
  rw [ite_eq_left le_rfl]

/-- Test 4: the Kassel special case at `E = 2`, `E₀ = 1` gives `1/2`. -/
example : tsPhaseSpaceRate 1 1 1 H1 (deriv (phaseSpaceCount 1 H2)) 2 = 1 / 2 := by
  rw [tsPhaseSpaceRate_harmonic_eq_kassel_of_reactantVolume one_pos 1 1 _ _ _ _ 1 one_pos one_pos
    (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) one_pos 2]
  simp [kasselRate]
  norm_num

end Coelestis.RateTheory.RT07ReactantDensityTest
