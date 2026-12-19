import CoelestisStatements.CriticalPhenomena.GHSFiniteGraph
import CoelestisStatements.CriticalPhenomena.GHSRepeatedSites

/-!
# CP-20 · The finite-graph GHS bound in the CP-42 Ursell convention

Group oriented bonds by their underlying unordered pair. With no diagonal
bonds this gives exactly the CP-12 subset Gibbs law. Thus the CP-42
third cumulant has the GHS sign for all triples, including distinct sites.
Nonuniform fields and nonuniform ferromagnetic bonds are allowed.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

variable {n : ℕ}

noncomputable def ghsSubsets (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  (∑ e : Fin n × Fin n, if A = {e.1,e.2} then J e.1 e.2 else 0) +
    ∑ i, if A = {i} then h i else 0

/-- Collecting singleton and pair terms recovers the original weight. -/
theorem ghs_subset_weight (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ)
    (hj : ∀ i, J i i = 0) (s : Fin n → Bool) :
    gksWeight (ghsSubsets J h) s = Real.exp (ghsLogWeight J h s) := by
  sorry

/-- The same third Ursell function used for the repeated-site theorem,
now with no equality assumption on the indices. -/
theorem ghs_ursell_all_sites (J : Fin n → Fin n → ℝ) (h : Fin n → ℝ)
    (hj : ∀ i, J i i = 0) (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i)
    (i j k : Fin n) : isingUrsell3 (ghsSubsets J h) i j k ≤ 0 := by
  sorry

end Coelestis.CriticalPhenomena
