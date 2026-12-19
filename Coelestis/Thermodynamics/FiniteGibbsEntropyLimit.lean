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
  classical
  let g : ι → ℝ := fun j => if E j = 0 then 1 else 0
  have hw (j : ι) : Tendsto (fun β : ℝ => Real.exp (-E j * β)) atTop (𝓝 (g j)) := by
    by_cases h : E j = 0
    · simp [g, h]
    · have hp := lt_of_le_of_ne (hE j) (Ne.symm h)
      rw [show g j = 0 by simp [g, h]]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))
  have hs : ∑ j, g j = ((Finset.univ.filter (fun j => E j = 0)).card : ℝ) := by
    simp [g, Finset.sum_boole]
  have hc : 0 < (Finset.univ.filter (fun j => E j = 0)).card := by
    obtain ⟨j, hj⟩ := hGround
    exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  have hz := tendsto_finsetSum Finset.univ (fun j _ => hw j)
  rw [hs] at hz
  exact (hw i).div hz (by exact_mod_cast hc.ne')

/-- Low-temperature residual entropy equals the logarithm of ground degeneracy. -/
theorem finite_gibbs_entropy_tendsto {ι : Type*} [Fintype ι] (E : ι → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hGround : ∃ i, E i = 0) :
    Tendsto (finiteGibbsEntropy E) atTop
      (𝓝 (Real.log (Finset.univ.filter (fun j => E j = 0)).card)) := by
  classical
  let ground := Finset.univ.filter (fun j => E j = 0)
  have hcard : 0 < (ground.card : ℝ) := by
    obtain ⟨j, hj⟩ := hGround
    have hg : 0 < ground.card := Finset.card_pos.mpr ⟨j, by simp [ground, hj]⟩
    exact_mod_cast hg
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (Real.continuous_negMulLog.tendsto _).comp (finite_gibbs_probability_tendsto E hE hGround i)
  change Tendsto (finiteGibbsEntropy E) atTop
    (𝓝 (∑ i, Real.negMulLog ((if E i = 0 then 1 else 0) / (ground.card : ℝ)))) at ht
  convert ht using 2
  rw [show (∑ i, Real.negMulLog ((if E i = 0 then 1 else 0) / (ground.card : ℝ))) =
      ∑ i, if E i = 0 then Real.negMulLog (1 / (ground.card : ℝ)) else 0 by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change Real.log (ground.card : ℝ) = (ground.card : ℝ) * Real.negMulLog (1 / (ground.card : ℝ))
  simp only [Real.negMulLog_eq_neg, Real.log_div one_ne_zero hcard.ne', Real.log_one]
  field_simp
  ring

/-- Finite-spectrum Nernst heat theorem when ground multiplicity is preserved. -/
theorem finite_gibbs_nernst {ι κ : Type*} [Fintype ι] [Fintype κ] (E : ι → ℝ) (F : κ → ℝ)
    (hE : ∀ i, 0 ≤ E i) (hF : ∀ j, 0 ≤ F j) (hGroundE : ∃ i, E i = 0)
    (hGroundF : ∃ j, F j = 0)
    (hCard : (Finset.univ.filter (fun i => E i = 0)).card =
      (Finset.univ.filter (fun j => F j = 0)).card) :
    Tendsto (fun β => finiteGibbsEntropy E β - finiteGibbsEntropy F β) atTop (𝓝 0) := by
  have h := (finite_gibbs_entropy_tendsto E hE hGroundE).sub
    (finite_gibbs_entropy_tendsto F hF hGroundF)
  rwa [hCard, sub_self] at h

end Coelestis.Thermodynamics
