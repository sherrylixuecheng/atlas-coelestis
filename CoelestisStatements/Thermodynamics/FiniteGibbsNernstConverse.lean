import CoelestisStatements.Thermodynamics.FiniteGibbsEntropyLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Equal ground degeneracy is necessary for the Nernst limit (TH-32, TH-23)

Theory: for two finite Gibbs spectra with ground energy zero, the entropy difference at
infinite inverse temperature is the difference of the logarithms of the ground degeneracies.
Assumptions: finite index types, nonnegative energies, a zero-energy level in each spectrum.
Results: the limit without a degeneracy hypothesis, the equivalence "limit zero iff equal
ground degeneracy", and the counterexample with spectra `{0, 1}` and `{0, 0}`.
Proof sketch: subtract the two residual entropies of TH-32.3 and use injectivity of the
logarithm on positive reals.
Not covered: infinite spectra and a rate of convergence.
Catalogue ids: TH-32, TH-23. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.Thermodynamics

/-- The low-temperature entropy difference is `log g_E - log g_F`. -/
theorem finite_gibbs_entropy_difference_tendsto {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ℝ) (F : κ → ℝ) (hE : ∀ i, 0 ≤ E i) (hF : ∀ j, 0 ≤ F j)
    (hGroundE : ∃ i, E i = 0) (hGroundF : ∃ j, F j = 0) :
    Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop
      (𝓝 (Real.log (Finset.univ.filter (fun i => E i = 0)).card -
        Real.log (Finset.univ.filter (fun j => F j = 0)).card)) := by
  sorry

/-- The Nernst limit holds exactly when the ground degeneracies agree. -/
theorem finite_gibbs_nernst_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ℝ) (F : κ → ℝ) (hE : ∀ i, 0 ≤ E i) (hF : ∀ j, 0 ≤ F j)
    (hGroundE : ∃ i, E i = 0) (hGroundF : ∃ j, F j = 0) :
    Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop (𝓝 0) ↔
      (Finset.univ.filter (fun i => E i = 0)).card =
        (Finset.univ.filter (fun j => F j = 0)).card := by
  sorry

/-- Counterexample: all hypotheses of `finite_gibbs_nernst` except equal degeneracy hold for
the spectra `{0, 1}` and `{0, 0}`, and the entropy difference tends to `-log 2`. -/
theorem nernst_limit_fails_without_equal_degeneracy :
    ∃ E F : Bool → ℝ, (∀ i, 0 ≤ E i) ∧ (∀ j, 0 ≤ F j) ∧ (∃ i, E i = 0) ∧ (∃ j, F j = 0) ∧
      Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop
        (𝓝 (-Real.log 2)) ∧
      ¬ Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop (𝓝 0) := by
  sorry

end Coelestis.Thermodynamics
