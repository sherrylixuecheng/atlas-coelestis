import Coelestis.RateTheory.DebyeSmoluchowskiRate

/-!
# Debye factor in the Smoluchowski rate: tests

Non-vacuity: with no interaction (`U = 0`), `D = R = c∞ = β = 1`, the constructed Debye profile
satisfies every hypothesis of `debye_flux` and `debye_unique` jointly. Known answers: the tail
integral `∫_2^∞ ds/s²` is `1/2`, the rate for `D = R = 1` and `U = 0` is `4π`, and the
zero-potential profile at `r = 2` with `c∞ = 1`, `R = 1` is `1/2`.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Filter Topology MeasureTheory

/-- All hypotheses of `debye_flux` hold together for the `U = 0` Debye profile. -/
example :
    let U : ℝ → ℝ := fun _ => 0
    let c : ℝ → ℝ := debyeProfile 1 1 U 1
    ContinuousOn U (Set.Ici 1) ∧ IntegrableOn (debyeWeight 1 U) (Set.Ioi 1) ∧
      Tendsto U atTop (𝓝 0) ∧
      DifferentiableOn ℝ (fun s => Real.exp (1 * U s) * c s) (Set.Ioi 1) ∧
      (∀ r ∈ Set.Ioi (1 : ℝ), HasDerivAt (fun s => s ^ 2 * 1 * Real.exp (-(1 * U s)) *
        deriv (fun t => Real.exp (1 * U t) * c t) s) 0 r) ∧
      ContinuousWithinAt c (Set.Ici 1) 1 ∧ c 1 = 0 ∧ Tendsto c atTop (𝓝 1) := by
  intro U c
  have hInt : IntegrableOn (debyeWeight 1 U) (Set.Ioi 1) :=
    integrableOn_debyeWeight_zero 1 one_pos
  have hU : ContinuousOn U (Set.Ici 1) := continuousOn_const
  have hRad := debyeProfile_radial 1 1 1 U one_pos hU hInt
  have hBd := debyeProfile_boundary 1 1 U one_pos hU hInt tendsto_const_nhds
  exact ⟨hU, hInt, tendsto_const_nhds, hRad.1, hRad.2, hBd.1, hBd.2.1, hBd.2.2⟩

/-- Consequently its flux is `4π` through every sphere `r > 1`. -/
example (r : ℝ) (hr : r ∈ Set.Ioi (1 : ℝ)) :
    debyeInwardFlux 1 1 (fun _ => 0) (debyeProfile 1 1 (fun _ => 0) 1) r = 4 * Real.pi := by
  have hInt : IntegrableOn (debyeWeight 1 (fun _ : ℝ => (0 : ℝ))) (Set.Ioi 1) :=
    integrableOn_debyeWeight_zero 1 one_pos
  have hU : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 1) := continuousOn_const
  have hRad := debyeProfile_radial 1 1 1 (fun _ => 0) one_pos hU hInt
  have hBd := debyeProfile_boundary 1 1 (fun _ => 0) one_pos hU hInt tendsto_const_nhds
  rw [debye_flux 1 1 1 (fun _ => 0) _ one_pos one_pos hU hInt tendsto_const_nhds hRad.1 hRad.2
    hBd.1 hBd.2.1 hBd.2.2 r hr, debyeRate_zero_potential 1 1 one_pos, smoluchowskiRate]
  ring

/-- Known answer: `∫_2^∞ ds/s² = 1/2`. -/
example : debyeTail 1 (fun _ => 0) 2 = 1 / 2 :=
  debyeTail_zero_potential 1 two_pos

/-- Known answer: `k = 4π` for `D = R = 1` and no interaction. -/
example (β : ℝ) : debyeRate 1 β (fun _ => 0) 1 = 4 * Real.pi := by
  rw [debyeRate_zero_potential 1 β one_pos, smoluchowskiRate]
  ring

/-- Known answer: the zero-potential profile with `c∞ = R = 1` equals `1/2` at `r = 2`. -/
example : debyeProfile 1 1 (fun _ => 0) 1 2 = 1 / 2 := by
  rw [debyeProfile_zero_potential 1 1 one_pos two_pos, smoluchowskiProfile]
  norm_num

end Coelestis.RateTheory
