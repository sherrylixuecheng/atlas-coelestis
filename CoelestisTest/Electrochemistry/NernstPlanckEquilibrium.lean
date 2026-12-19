import Coelestis.Electrochemistry.NernstPlanckEquilibrium

/-! Non-vacuity and endpoint known answer for EC-06. -/

namespace CoelestisTest.Electrochemistry

open Set ComparatorChallenges.NernstPlanckEquilibrium

example :
    ModelAssumptions 1 1 1 ∧
      (∀ x : ℝ, HasDerivAt linearPotential 1 x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt boltzmannProfile (-(1 * 1 * boltzmannProfile x * 1)) x) ∧
      boltzmannProfile 0 ≠ boltzmannProfile 1 :=
  zeroFluxEquilibrium_witness

example (c : ℝ → ℝ) (hc : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt c (-c x) x) :
    c 1 = c 0 * Real.exp (-1) := by
  obtain ⟨hModel, hPotential, _, _⟩ := zeroFluxEquilibrium_witness
  have h := Coelestis.Electrochemistry.nernst_planck_zero_flux_equilibrium
    1 1 1 c linearPotential (fun _ => 1) hModel hPotential
    (fun x hx => by simpa using hc x hx) 1 (by norm_num)
  simpa [linearPotential] using h

end CoelestisTest.Electrochemistry
