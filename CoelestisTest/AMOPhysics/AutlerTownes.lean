import Coelestis.AMOPhysics.AutlerTownes
import AxQM.Concrete.DetunedRabiAbsorption

/-!
# Tests for AM-19 · AC Stark shift and Autler–Townes splitting

1. **The hypotheses can hold together** (the statements are not vacuous): `Δ = 3`, `Ω = 4` satisfy
   `Δ² + Ω² > 0`, `Δ ≠ 0` and `Ω ≠ 0`, as needed by `drivenMixingAngle_cos_sin`,
   `lightShift_approx` and `autlerTownes_probeLine_iff`.
2. **Known answers**:
   * resonance `Δ = 0`, `Ω = 2`: dressed energies `±1 = ±Ω/2`, mixing angle `π/4`;
   * `Δ = 3`, `Ω = 4`: generalized Rabi frequency `5`, dressed energies `1` and `-4`, light shift
     `1`, ground-state population of `|+⟩` `cos²θ = 4/5`; the probe lines of the three-level
     system with `ω₀ = 10` are `11` and `6`, split by `5`;
   * `Δ = 12`, `Ω = 5`: light shift exactly `1/2`, against the leading-order `Ω²/(4Δ) = 25/48`,
     within the proven bound `Ω⁴/(16Δ³)`;
   * no coupling field `Ω = 0`: the bare probe line at `ω₀` is present;
   * the rotating-frame Hamiltonian is the AM-09 block `detunedBlock (-Δ/2) (Ω/2)` shifted by
     `-Δ/2`.
-/

namespace Coelestis.AMOPhysics.Test

open Coelestis.AMOPhysics Matrix

private lemma rabi_3_4 : generalizedRabi 3 4 = 5 := by
  rw [generalizedRabi, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma rabi_12_5 : generalizedRabi 12 5 = 13 := by
  rw [generalizedRabi, show (12 : ℝ) ^ 2 + 5 ^ 2 = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Test 1: the hypotheses are satisfiable together. -/
example : ∃ Δ Ω : ℝ, 0 < Δ ^ 2 + Ω ^ 2 ∧ Δ ≠ 0 ∧ Ω ≠ 0 :=
  ⟨3, 4, by norm_num, by norm_num, by norm_num⟩

/-- Known answer: on resonance the dressed energies are `±Ω/2 = ±1` for `Ω = 2`. -/
example : dressedPlus 0 2 = 1 ∧ dressedMinus 0 2 = -1 := by
  obtain ⟨hp, hm, -⟩ := driven_resonance 0 2
  rw [hp, hm]; norm_num

/-- Known answer: on resonance the dressed states are equal mixtures, `θ = π/4`. -/
example : drivenMixingAngle 0 2 = Real.pi / 4 :=
  (driven_resonance 0 2).2.2.2.1 (by norm_num)

/-- Known answer: `Δ = 3`, `Ω = 4` gives dressed energies `1` and `-4`, and light shift `1`. -/
example : dressedPlus 3 4 = 1 ∧ dressedMinus 3 4 = -4 ∧ lightShift 3 4 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dressedPlus, rabi_3_4]; norm_num
  · rw [dressedMinus, rabi_3_4]; norm_num
  · rw [lightShift, dressedPlus, rabi_3_4]; norm_num

/-- Known answer: the ground-state weight of `|+⟩` at `Δ = 3`, `Ω = 4` is `cos²θ = 4/5`. -/
example : Real.cos (drivenMixingAngle 3 4) ^ 2 = 4 / 5 := by
  rw [(drivenMixingAngle_cos_sin 3 4 (by norm_num)).2.2.1, rabi_3_4]; norm_num

/-- Known answer: with `ω₀ = 10`, `Δ = 3`, `Ω = 4` the probe sees exactly the lines `11` and `6`,
split by `5`. -/
example (ω : ℝ) : (IsProbeLine (autlerTownesHamiltonian 10 3 4) ω ↔ ω = 11 ∨ ω = 6) ∧
    (11 : ℝ) - 6 = generalizedRabi 3 4 := by
  have hp : dressedPlus 3 4 = 1 := by rw [dressedPlus, rabi_3_4]; norm_num
  have hm : dressedMinus 3 4 = -4 := by rw [dressedMinus, rabi_3_4]; norm_num
  obtain ⟨-, hiff, -⟩ := autlerTownes_probeLine_iff 10 3 4 (by norm_num) ω
  rw [hiff, hp, hm, rabi_3_4]
  norm_num

/-- Known answer: `Δ = 12`, `Ω = 5` gives light shift `1/2`; the leading-order value is `25/48`,
and the error `1/48` is within the bound `Ω⁴/(16Δ³) = 625/27648`. -/
example : lightShift 12 5 = 1 / 2 ∧
    |lightShift 12 5 - (5 : ℝ) ^ 2 / (4 * 12)| ≤ (5 : ℝ) ^ 4 / (16 * |(12 : ℝ)| ^ 3) := by
  refine ⟨?_, (lightShift_approx 12 5 (by norm_num)).1⟩
  rw [lightShift, dressedPlus, rabi_12_5]; norm_num

/-- Known answer: without the coupling field the bare probe line at `ω₀` is present. -/
example : IsProbeLine (autlerTownesHamiltonian 7 3 0) 7 := by
  refine ⟨![0, 1, 0], ?_, by simp⟩
  ext i; fin_cases i <;>
    simp [autlerTownesHamiltonian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Link to AM-09: over `ℂ` the rotating-frame Hamiltonian is `-(Δ/2)·1` plus the imported
traceless block `detunedBlock (-Δ/2) (Ω/2)`. -/
example (Δ Ω : ℝ) :
    (drivenHamiltonian Δ Ω).map (fun x : ℝ => (x : ℂ)) =
      (-(Δ / 2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        AxQM.Concrete.detunedBlock (-(Δ / 2)) (Ω / 2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [drivenHamiltonian, AxQM.Concrete.detunedBlock]; ring

end Coelestis.AMOPhysics.Test
