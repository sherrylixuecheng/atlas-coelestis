import Coelestis.Electrochemistry.NernstPlanckEquilibrium

/-! Non-vacuity, concrete applications and endpoint known answers for EC-32, the local proof
of the imported EC-06 statement (single-species zero-flux Nernst–Planck equilibrium). -/

namespace CoelestisTest.Electrochemistry

open Set ComparatorChallenges.NernstPlanckEquilibrium

example :
    ModelAssumptions 1 1 1 ∧
      (∀ x : ℝ, HasDerivAt linearPotential 1 x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt boltzmannProfile (-(1 * 1 * boltzmannProfile x * 1)) x) ∧
      boltzmannProfile 0 ≠ boltzmannProfile 1 :=
  zeroFluxEquilibrium_witness

/-- Known answer: the Boltzmann profile is one at the origin. -/
example : boltzmannProfile 0 = 1 := by
  simp [boltzmannProfile]

/-- The theorem applied to the non-constant Boltzmann profile `exp (-x)` in the unit field
(`L = κ = z = 1`), at the interior point `x = 1/2`, with every hypothesis discharged. -/
example : boltzmannProfile (1 / 2) =
    boltzmannProfile 0 * Real.exp (-(1 * 1 * (linearPotential (1 / 2) - linearPotential 0))) := by
  obtain ⟨hModel, hPotential, hProfile, _⟩ := zeroFluxEquilibrium_witness
  exact Coelestis.Electrochemistry.nernst_planck_zero_flux_equilibrium
    1 1 1 boltzmannProfile linearPotential (fun _ => 1) hModel hPotential hProfile
    (1 / 2) (by norm_num)

/-- An uncharged solute (`z = 0`) in a cell of length 2 with `κ = 3`: a uniform profile
satisfies the zero-flux law, and the theorem returns a trivial Boltzmann factor. -/
example : (fun _ : ℝ => (3 : ℝ)) 1 =
    (fun _ : ℝ => (3 : ℝ)) 0 *
      Real.exp (-(3 * 0 * (linearPotential 1 - linearPotential 0))) :=
  Coelestis.Electrochemistry.nernst_planck_zero_flux_equilibrium
    2 3 0 (fun _ => 3) linearPotential (fun _ => 1) ⟨by norm_num, by norm_num⟩
    zeroFluxEquilibrium_witness.2.1
    (fun x _ => by simpa using hasDerivAt_const x (3 : ℝ)) 1 (by norm_num)

/-- Any solution of the unit-field ODE on the unit cell decays by `exp (-1)` across it. -/
example (c : ℝ → ℝ) (hc : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt c (-c x) x) :
    c 1 = c 0 * Real.exp (-1) := by
  obtain ⟨hModel, hPotential, _, _⟩ := zeroFluxEquilibrium_witness
  have h := Coelestis.Electrochemistry.nernst_planck_zero_flux_equilibrium
    1 1 1 c linearPotential (fun _ => 1) hModel hPotential
    (fun x hx => by simpa using hc x hx) 1 (by norm_num)
  simpa [linearPotential] using h

end CoelestisTest.Electrochemistry
