import Coelestis.ClassicalDynamics.FreeEnergyPerturbation

/-!
# Tests for MD-11 · Zwanzig free-energy perturbation identity (finite state space)

1. **The hypotheses can hold together** (the statements are not vacuous): a two-state space
   `Fin 2` is a nonempty `Fintype`, and `β = 1` satisfies both `β ≠ 0` and `0 < β`.
2. **Known answer** (two-state system, `β = 1`): the reference energies are `U₀ = (0, 0)` and the
   target energies `U₁ = (0, log 2)`. Then `Z₀ = 2`, `Z₁ = 1 + 1/2 = 3/2`, the reference
   probabilities are `(1/2, 1/2)` and `⟨exp(−ΔU)⟩₀ = (1 + 1/2)/2 = 3/4 = Z₁/Z₀`. Zwanzig's identity
   then gives `exp(−(F₁ − F₀)) = 3/4`, i.e. `F₁ − F₀ = log (4/3)`; the Gibbs–Bogoliubov bound
   reads `log (4/3) ≤ ⟨ΔU⟩₀ = (log 2)/2`.
3. **Reweighting known answer**: the target probability of state 1 is `(1/2)/(3/2) = 1/3`, and
   reweighting the reference ensemble with `A = indicator of state 1` returns `1/3`.
-/

namespace Coelestis.ClassicalDynamics.FEPTest

open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
open Coelestis.ClassicalDynamics

/-- Reference energies of the two-state system. -/
private noncomputable def U0 : Fin 2 → ℝ := ![0, 0]

/-- Target energies of the two-state system. -/
private noncomputable def U1 : Fin 2 → ℝ := ![0, Real.log 2]

/-- Test 1: the hypotheses hold together on a two-state space. -/
example : Nonempty (Fin 2) ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 := ⟨⟨0⟩, one_ne_zero, one_pos⟩

private theorem exp_neg_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- Test 2a: `⟨exp(−ΔU)⟩₀ = 3/4` by direct computation. -/
private theorem avg_known : boltzAvg 1 U0 (fun x => Real.exp (-1 * (U1 x - U0 x))) = 3 / 4 := by
  simp [boltzAvg, boltz, Z, U0, U1, Fin.sum_univ_two, exp_neg_log2]
  norm_num

/-- Test 2b: Zwanzig's identity gives `exp(−(F₁ − F₀)) = 3/4`. -/
example : Real.exp (-1 * (freeEnergy 1 U1 - freeEnergy 1 U0)) = 3 / 4 := by
  rw [zwanzig_forward 1 one_ne_zero, avg_known]

/-- Test 2c: and the free-energy difference is `log (4/3)`, checked against `Z₁/Z₀` directly. -/
example : freeEnergy 1 U1 - freeEnergy 1 U0 = Real.log (4 / 3) := by
  rw [freeEnergy_sub_eq_neg_log_avg 1 one_ne_zero, avg_known]
  rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]; ring

/-- Test 2d: the free energies computed from the partition functions agree:
`F₁ − F₀ = −log Z₁ + log Z₀ = −log (3/2) + log 2`. -/
example : freeEnergy 1 U1 - freeEnergy 1 U0 = Real.log 2 - Real.log (3 / 2) := by
  simp [freeEnergy, Z, U0, U1, Fin.sum_univ_two, exp_neg_log2]
  norm_num; ring

/-- Test 2e: the Gibbs–Bogoliubov bound instance `log (4/3) ≤ (log 2)/2`. -/
example : freeEnergy 1 U1 - freeEnergy 1 U0 ≤ Real.log 2 / 2 := by
  have h := gibbsBogoliubov_upper 1 one_pos U0 U1
  have e : boltzAvg 1 U0 (fun x => U1 x - U0 x) = Real.log 2 / 2 := by
    simp [boltzAvg, boltz, Z, U0, U1, Fin.sum_univ_two]; ring
  rwa [e] at h

/-- Test 3: reweighting recovers the target probability `1/3` of state 1. -/
example : boltzAvg 1 U1 (fun x => if x = 1 then 1 else 0) = 1 / 3 := by
  rw [boltzAvg_reweight 1 U0 U1, avg_known]
  simp [boltzAvg, boltz, Z, U0, U1, Fin.sum_univ_two, exp_neg_log2]
  norm_num

end Coelestis.ClassicalDynamics.FEPTest
