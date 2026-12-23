import Coelestis.QuantumInformation.DeutschJozsa

/-!
# Tests for QI-20 · Deutsch–Jozsa algorithm

1. **Non-vacuity.** The promise can hold either way: for `n = 1` the function `f ≡ 0` is constant
   and the identity bit `f x = x₀` is balanced; for `n = 2` the parity `x₀ ⊕ x₁` is balanced. The
   two branches are therefore both inhabited, and the theorems decide them correctly.
2. **Known answers**:
   * `H^{⊗1}` has entries `1/√2` except `⟨1|H|1⟩ = −1/√2`;
   * `U_f |x, 0⟩ = |x, f x⟩` for `f x = x₀` at `x = 1`;
   * the output amplitude for `n = 1`, `f x = x₀` at `y = 1` is `A(1) = 1`, so the
     register reads `1`;
   * for `n = 2` and `f = AND` (neither constant nor balanced) the all-zeros probability is
     `|(3 − 1)/4|² = 1/4`, so outside the promise the outcome decides nothing.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Matrix

/-- The identity bit `f x = x₀` on one qubit. -/
private def djId1 : DJBits 1 → Fin 2 := fun x => x 0

/-- The parity `f x = x₀ + x₁` on two qubits. -/
private def djParity2 : DJBits 2 → Fin 2 := fun x => x 0 + x 1

/-- `AND` on two qubits: neither constant nor balanced. -/
private def djAnd2 : DJBits 2 → Fin 2 := fun x => x 0 * x 1

/-- Non-vacuity: a constant function exists for `n = 1`. -/
example : djConstant (fun _ : DJBits 1 => (0 : Fin 2)) := ⟨0, fun _ => rfl⟩

/-- Non-vacuity: `f x = x₀` is balanced for `n = 1`. -/
example : djBalanced djId1 := by unfold djBalanced; decide

/-- Non-vacuity: the parity of two bits is balanced for `n = 2`. -/
example : djBalanced djParity2 := by unfold djBalanced; decide

/-- `AND` violates the promise. -/
example : ¬ djConstant djAnd2 ∧ ¬ djBalanced djAnd2 := by
  refine ⟨?_, by unfold djBalanced; decide⟩
  rintro ⟨c, hc⟩
  have h0 := hc ![0, 0]
  have h1 := hc ![1, 1]
  simp [djAnd2] at h0 h1
  rw [← h0] at h1; exact absurd h1 (by decide)

/-- Constant `f ≡ 1` on one qubit: the register reads `0` with probability `1`. -/
example : djProbZeros (fun _ : DJBits 1 => (1 : Fin 2)) = 1 :=
  djProbZeros_of_constant _ ⟨1, fun _ => rfl⟩

/-- Balanced `f x = x₀`: the register reads `0` with probability `0`, and the algorithm reports
"balanced". -/
example : djProbZeros djId1 = 0 ∧ ¬ djConstant djId1 := by
  have hBal : djBalanced djId1 := by unfold djBalanced; decide
  refine ⟨djProbZeros_of_balanced _ hBal, fun hConst => ?_⟩
  have := ((deutschJozsa_decides djId1 (Or.inr hBal)).1).2 hConst
  rw [djProbZeros_of_balanced _ hBal] at this
  exact zero_ne_one this

/-- Balanced parity on two qubits is detected. -/
example : djProbZeros djParity2 = 0 := djProbZeros_of_balanced _ (by unfold djBalanced; decide)

/-- Known answer: the entries of `H^{⊗1}`. -/
example : djHadamard 1 ![0] ![0] = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
    djHadamard 1 ![1] ![1] = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [djHadamard, djDot, neg_div]

/-- Known answer: `U_f |1, 0⟩ = |1, f 1⟩ = |1, 1⟩` for `f x = x₀`. -/
example : djOracle djId1 *ᵥ Pi.single (![1], 0) 1 = Pi.single (![1], 1) 1 := by
  rw [djOracle_mulVec_basis]; rfl

/-- Known answer: for `f x = x₀` the output is `|1⟩ ⊗ |−⟩`, i.e. `A(1) = 1` and `A(0) = 0`. -/
example : djAmp djId1 ![1] = 1 ∧ djAmp djId1 ![0] = 0 := by
  have hs : ∀ g : DJBits 1 → ℂ, ∑ x, g x = g ![0] + g ![1] := by
    intro g
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    congr 1 <;> congr 1 <;> funext i <;> fin_cases i <;> rfl
  simp only [djAmp, hs]
  simp [djId1, djDot]
  norm_num

/-- Known answer outside the promise: for `f = AND` on two qubits the all-zeros probability is
`|(1 + 1 + 1 − 1)/4|² = 1/4`. -/
example : djProbZeros djAnd2 = 1 / 4 := by
  have hs : ∀ g : DJBits 2 → ℂ, ∑ x, g x = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
    intro g
    rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    have e : ∀ a b : Fin 2, (piFinTwoEquiv fun _ => Fin 2).symm (a, b) = ![a, b] := by
      intro a b; funext i; fin_cases i <;> rfl
    simp only [e]; ring
  rw [djProbZeros_eq, hs]
  simp [djAnd2]
  norm_num

end Coelestis.QuantumInformation.Test
