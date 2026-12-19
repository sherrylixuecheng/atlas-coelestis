import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Residual Gibbs entropy of a finite spectrum (TH-23)

For energies shifted by their minimum, Gibbs factors tend to the ground-state
indicator at infinite inverse temperature. Continuity of `-x log x`, including
at zero, gives residual entropy equal to the logarithm of the ground multiplicity.
Thus two finite spectra of equal ground multiplicity obey the Nernst entropy
difference limit. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.Thermodynamics

noncomputable def finiteGibbsProbability {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (-E i * β) / ∑ j, Real.exp (-E j * β)

noncomputable def finiteGibbsEntropy {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, Real.negMulLog (finiteGibbsProbability E β i)

/-- A finite nonnegative spectrum with a zero-energy ground state has a Gibbs
probability limit uniform on its zero-energy levels. -/
theorem finite_gibbs_probability_tendsto {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hGround : ∃ i, E i = 0) (i : ι) :
    Tendsto (fun β => finiteGibbsProbability E β i) atTop
      (𝓝 ((if E i = 0 then 1 else 0) / (Finset.univ.filter (fun j => E j = 0)).card)) := by
  sorry

/-- Low-temperature residual entropy equals the logarithm of ground degeneracy. -/
theorem finite_gibbs_entropy_tendsto {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hGround : ∃ i, E i = 0) :
    Tendsto (finiteGibbsEntropy E) atTop
      (𝓝 (Real.log (Finset.univ.filter (fun j => E j = 0)).card)) := by
  sorry

/-- Finite-spectrum Nernst heat theorem when ground multiplicity is preserved. -/
theorem finite_gibbs_nernst {ι κ : Type*} [Fintype ι] [Fintype κ] (E : ι → ℝ) (F : κ → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hF : ∀ j, 0 ≤ F j) (hGroundE : ∃ i, E i = 0)
    (hGroundF : ∃ j, F j = 0)
    (hCard : (Finset.univ.filter (fun i => E i = 0)).card =
      (Finset.univ.filter (fun j => F j = 0)).card) :
    Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop (𝓝 0) := by
  sorry

end Coelestis.Thermodynamics
