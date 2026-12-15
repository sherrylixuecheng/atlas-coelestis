import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BC-09 · Adair saturation and the equilibrium KNF sequential model

For a macromolecule with a positive number of sites and equilibrium occupancy weights βᵢ xⁱ,
the Adair saturation is the mean occupancy divided by the site count. The strictly positive
aggregate coefficients βᵢ already include site multiplicity. Log-concentration differentiation
gives the occupancy variance divided by the site count. The Hill slope bound uses i² ≤ n i.
Binomial coefficients give the independent identical-site isotherm.

In the equilibrium KNF model, occupancy selects the subunit conformation, and microstate weights
factor into intrinsic binding factors and normalized pairwise contact factors. Summing over
occupancy classes gives the Adair coefficients. Conformational kinetics are outside this model.
-/

namespace Coelestis.Biochemistry

open Finset

/-- Unnormalized occupancy moment. Moment zero is the binding polynomial. -/
noncomputable def adairMoment (n : ℕ) (β : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), (i : ℝ) ^ k * (β i * x ^ i)

/-- Fractional saturation, the normalized occupancy first moment per site. -/
noncomputable def adairSaturation (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  adairMoment n β x 1 / ((n : ℝ) * adairMoment n β x 0)

/-- The derivative of the log odds of occupancy with respect to log concentration. -/
noncomputable def adairHillSlope (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun u => Real.log (adairSaturation n β (Real.exp u) /
    (1 - adairSaturation n β (Real.exp u)))) (Real.log x)

/-- Log-concentration derivative of saturation equals occupancy variance divided by site count. -/
theorem adair_saturation_log_deriv (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (u : ℝ) :
    HasDerivAt (fun v => adairSaturation n β (Real.exp v))
      ((adairMoment n β (Real.exp u) 2 * adairMoment n β (Real.exp u) 0 -
          adairMoment n β (Real.exp u) 1 ^ 2) /
        ((n : ℝ) * adairMoment n β (Real.exp u) 0 ^ 2)) u := sorry

/-- Adair saturation strictly increases at positive free ligand concentrations. -/
theorem adair_saturation_strictMonoOn (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) :
    StrictMonoOn (adairSaturation n β) (Set.Ioi 0) := sorry

/-- Binomial Adair coefficients give the independent identical-site isotherm. -/
theorem adair_saturation_binomial (n : ℕ) (hn : 0 < n) (K x : ℝ)
    (hK : 0 ≤ K) (hx : 0 ≤ x) :
    adairSaturation n (fun i => (n.choose i : ℝ) * K ^ i) x = K * x / (1 + K * x) := sorry

/-- The Hill slope is site count times variance divided by the product of mean bound and free counts. -/
theorem adair_hill_slope_eq (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (x : ℝ) (hx : 0 < x) :
    adairHillSlope n β x =
      (n : ℝ) * (adairMoment n β x 2 * adairMoment n β x 0 - adairMoment n β x 1 ^ 2) /
        (adairMoment n β x 1 * ((n : ℝ) * adairMoment n β x 0 - adairMoment n β x 1)) := sorry

/-- The Hill slope is at most the number of sites for the Adair occupancy model. -/
theorem adair_hill_slope_le (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (x : ℝ) (hx : 0 < x) :
    adairHillSlope n β x ≤ n := sorry

/-- KNF microstate's concentration-independent factor. A member of the occupied-site set
has changed conformation. The contact constants are normalized to the empty-empty contact
factor of one. The contact list represents each physical contact once. -/
noncomputable def knfFactor (n : ℕ) (contacts : Finset (Fin n × Fin n))
    (K mixed both : ℝ) (occupied : Finset (Fin n)) : ℝ :=
  K ^ occupied.card * ∏ e ∈ contacts,
    if e.1 ∈ occupied then (if e.2 ∈ occupied then both else mixed)
    else (if e.2 ∈ occupied then mixed else 1)

/-- Aggregate KNF coefficient for occupancy i, by summing the corresponding microstates. -/
noncomputable def knfAdairCoefficient (n : ℕ) (contacts : Finset (Fin n × Fin n))
    (K mixed both : ℝ) (i : ℕ) : ℝ :=
  ∑ occupied ∈ ((univ : Finset (Fin n)).powersetCard i), knfFactor n contacts K mixed both occupied

/-- The KNF contact model has the Adair moments obtained by grouping occupancy classes. -/
theorem knf_adair_moment (n : ℕ) (contacts : Finset (Fin n × Fin n))
    (K mixed both x : ℝ) (k : ℕ) :
    adairMoment n (knfAdairCoefficient n contacts K mixed both) x k =
      ∑ occupied ∈ ((univ : Finset (Fin n)).powerset),
        (occupied.card : ℝ) ^ k * (knfFactor n contacts K mixed both occupied * x ^ occupied.card) := sorry

/-- A KNF dimer with one contact. At unit intrinsic affinity and unit double-occupancy factor,
a mixed contact factor greater than one yields a Hill slope below one at half saturation. -/
theorem knf_dimer_negative_cooperativity (mixed : ℝ) (hmixed : 1 < mixed) :
    let β := knfAdairCoefficient 2 {(0, 1)} 1 mixed 1
    adairSaturation 2 β 1 = 1 / 2 ∧ adairHillSlope 2 β 1 < 1 := sorry

end Coelestis.Biochemistry
