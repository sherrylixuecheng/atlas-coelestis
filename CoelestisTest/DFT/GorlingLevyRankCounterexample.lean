import Coelestis.DFT.GorlingLevyRankCounterexample

/-!
# DF-19 · Site densities and decoupled reference

At zero coupling and zero potential the reference satisfies the eigenvalue equation and has
densities one and zero. The same density cannot be maintained at coupling one even when the
coefficient of the site-one potential is arbitrary.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace CoelestisTest.DFT.GorlingLevyRankCounterexample

open Coelestis.DFT Coelestis.DFT.GorlingLevyRankCounterexample

example : normalizedDensity none reference = 1 ∧
    normalizedDensity (some ()) reference = 0 := by
  have hZero : referenceHamiltonian reference = 0 := by
    ext i
    change (Matrix.mulVec (Matrix.diagonal ![0, 1]) (fun j => reference j)) i = 0
    fin_cases i <;> simp [Matrix.mulVec_diagonal, reference]
  simp only [normalizedDensity, siteDensity, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, hZero, sub_zero, inner_zero_right]
  norm_num [reference, EuclideanSpace.inner_single_left]

example :
    ∃ (ψ : State) (energy : ℂ),
      ((referenceHamiltonian.restrictScalars ℝ) + (0 : ℝ) • (interaction.restrictScalars ℝ) -
        pinnedPotential 0) ψ = energy • ψ ∧
      ⟪reference, ψ⟫_ℂ = ⟪reference, reference⟫_ℂ ∧
      ∀ r, normalizedDensity r ψ = normalizedDensity r reference := by
  have ⟨_, _, hReferenceEnergy, _⟩ := gorlingLevy_rank_counterexample
  refine ⟨reference, 0, ?_, rfl, fun _ => rfl⟩
  simpa [pinnedPotential] using hReferenceEnergy

example (u : Unit → ℝ) :
    ¬ ∃ (ψ : State) (energy : ℂ),
      ((referenceHamiltonian.restrictScalars ℝ) + (1 : ℝ) • (interaction.restrictScalars ℝ) -
        pinnedPotential u) ψ = energy • ψ ∧
      ⟪reference, ψ⟫_ℂ = ⟪reference, reference⟫_ℂ ∧
      ∀ r, normalizedDensity r ψ = normalizedDensity r reference := by
  obtain ⟨_, _, _, _, _, _, _, _, hObstruction⟩ := gorlingLevy_rank_counterexample
  exact hObstruction 1 one_ne_zero u

end CoelestisTest.DFT.GorlingLevyRankCounterexample
