import Coelestis.ClassicalDynamics.UmbrellaReweighting

/-!
# Tests for MD-14 · Umbrella-sampling reweighting

Two states at `β = 1` with physical energy `U = 0` (each unbiased probability `1/2`) and an
umbrella bias `W(true) = log 2`, `W(false) = 0`. The biased weights are `1/2` and `1`, so the
biased probabilities are `1/3` and `2/3`, and `⟨e^{W}⟩_{U+W} = 1/3 · 2 + 2/3 · 1 = 4/3`.
Reweighting the biased bin `true` gives `(1/3 · 2) / (4/3) = 1/2`, the unbiased answer.
-/

namespace Coelestis.ClassicalDynamics

open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs

private noncomputable def physU : Bool → ℝ := fun _ => 0

private noncomputable def biasW : Bool → ℝ := fun b => if b then Real.log 2 else 0

private theorem filter_true :
    (Finset.univ.filter fun x : Bool => id x = true) = {true} := by decide

private theorem exp_log_two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)

/-- Known answer: the biased average of the reweighting factor is `Z_U / Z_{U+W} = 4/3`. -/
example : canonicalAverage 1 (physU + biasW) (fun x => Real.exp (1 * biasW x)) = 4 / 3 := by
  have hInv : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, exp_log_two]; norm_num
  norm_num [canonicalAverage, boltz, Z, Fintype.sum_bool, physU, biasW, exp_log_two, hInv]

/-- Known answer: the biased bin probability of `true` is `1/3`. -/
example : binProbability 1 (physU + fun x => biasW (id x)) id true = 1 / 3 := by
  have hInv : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, exp_log_two]; norm_num
  rw [binProbability, filter_true, Finset.sum_singleton]
  norm_num [boltz, Z, Fintype.sum_bool, physU, biasW, hInv]

/-- Known answer: the unbiased bin probability of `true` is `1/2`. -/
example : binProbability 1 physU id true = 1 / 2 := by
  rw [binProbability, filter_true, Finset.sum_singleton]
  norm_num [boltz, Z, Fintype.sum_bool, physU]

/-- Non-vacuity: the hypotheses of every MD-14 theorem hold together for this system. -/
example :
    canonicalAverage 1 physU (fun x => if x then 1 else 0) =
      canonicalAverage 1 (physU + biasW) (fun x => (if x then 1 else 0) * Real.exp (1 * biasW x)) /
        canonicalAverage 1 (physU + biasW) (fun x => Real.exp (1 * biasW x)) :=
  umbrella_reweighting_average one_pos physU biasW _

example :
    freeEnergy 1 physU - freeEnergy 1 (physU + biasW) =
      -(1 / 1) * Real.log (canonicalAverage 1 (physU + biasW) (fun x => Real.exp (1 * biasW x))) :=
  umbrella_freeEnergy_shift one_pos physU biasW

example (b : Bool) :
    binProbability 1 physU id b =
      binProbability 1 (physU + fun x => biasW (id x)) id b * Real.exp (1 * biasW b) /
        ∑ b', binProbability 1 (physU + fun x => biasW (id x)) id b' * Real.exp (1 * biasW b') :=
  umbrella_bin_unbias_histogram one_pos physU id biasW b

end Coelestis.ClassicalDynamics
