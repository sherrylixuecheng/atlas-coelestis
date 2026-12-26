import Coelestis.Thermodynamics.FiniteGibbsEntropyLimit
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
  exact (finite_gibbs_entropy_tendsto E hE hGroundE).sub
    (finite_gibbs_entropy_tendsto F hF hGroundF)

/-- The Nernst limit holds exactly when the ground degeneracies agree. -/
theorem finite_gibbs_nernst_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : ι → ℝ) (F : κ → ℝ) (hE : ∀ i, 0 ≤ E i) (hF : ∀ j, 0 ≤ F j)
    (hGroundE : ∃ i, E i = 0) (hGroundF : ∃ j, F j = 0) :
    Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop (𝓝 0) ↔
      (Finset.univ.filter (fun i => E i = 0)).card =
        (Finset.univ.filter (fun j => F j = 0)).card := by
  constructor
  · intro hNernst
    have hLimit := tendsto_nhds_unique hNernst
      (finite_gibbs_entropy_difference_tendsto E F hE hF hGroundE hGroundF)
    have hcE : 0 < (Finset.univ.filter (fun i => E i = 0)).card := by
      obtain ⟨i, hi⟩ := hGroundE
      exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    have hcF : 0 < (Finset.univ.filter (fun j => F j = 0)).card := by
      obtain ⟨j, hj⟩ := hGroundF
      exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    have hLog : Real.log ((Finset.univ.filter (fun i => E i = 0)).card : ℝ) =
        Real.log ((Finset.univ.filter (fun j => F j = 0)).card : ℝ) := by linarith
    have hCast := Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hcE))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hcF)) hLog
    exact Nat.cast_injective hCast
  · exact finite_gibbs_nernst E F hE hF hGroundE hGroundF

/-- Counterexample: all hypotheses of `finite_gibbs_nernst` except equal degeneracy hold for
the spectra `{0, 1}` and `{0, 0}`, and the entropy difference tends to `-log 2`. -/
theorem nernst_limit_fails_without_equal_degeneracy :
    ∃ E F : Bool → ℝ, (∀ i, 0 ≤ E i) ∧ (∀ j, 0 ≤ F j) ∧ (∃ i, E i = 0) ∧ (∃ j, F j = 0) ∧
      Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop
        (𝓝 (-Real.log 2)) ∧
      ¬ Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop (𝓝 0) := by
  let E : Bool → ℝ := fun b => if b then 1 else 0
  let F : Bool → ℝ := fun _ => 0
  have hE : ∀ i, 0 ≤ E i := by
    intro b
    cases b <;> norm_num [E]
  have hF : ∀ j, 0 ≤ F j := fun _ => le_rfl
  have hGroundE : ∃ i, E i = 0 := ⟨false, rfl⟩
  have hGroundF : ∃ j, F j = 0 := ⟨false, rfl⟩
  have hSetE : Finset.univ.filter (fun b : Bool => E b = 0) = {false} := by
    ext b
    cases b <;> norm_num [E]
  have hSetF : Finset.univ.filter (fun b : Bool => F b = 0) = Finset.univ := by
    ext b
    simp [F]
  have hLimit := finite_gibbs_entropy_difference_tendsto E F hE hF hGroundE hGroundF
  rw [hSetE, hSetF, Finset.card_singleton, Finset.card_univ, Fintype.card_bool, Nat.cast_one,
    Real.log_one, zero_sub, Nat.cast_ofNat] at hLimit
  refine ⟨E, F, hE, hF, hGroundE, hGroundF, hLimit, fun hZero => ?_⟩
  have hEq := tendsto_nhds_unique hZero hLimit
  have hPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end Coelestis.Thermodynamics
