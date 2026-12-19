import Mathlib.Analysis.SpecialFunctions.Sqrt
import Coelestis.QuantumInformation.SuperdenseCoding

/-!
# QI-105 · One-qubit realization of the equimodular squared Pauli spectrum

Use a normalized spinor (a,b+ic) with a,b,c real. The Bloch coordinates are
(2ab,2ac,a²−b²−c²). Setting a²=(1+1/√3)/2 and b²=c²=(1−1/√3)/4 gives
a physical spinor whose three squared coordinates are all 1/3. This is a
realization of the one-qubit exception beyond the imported integer table.
-/

namespace Coelestis.QuantumInformation

/-- Squared Pauli expectations of a normalized spinor (a, b + i c). -/
theorem qubit_equal_squared_pauli_witness :
    ∃ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
      (2 * a * b) ^ 2 = 1 / 3 ∧ (2 * a * c) ^ 2 = 1 / 3 ∧
      (a ^ 2 - b ^ 2 - c ^ 2) ^ 2 = 1 / 3 := by
  let u := 1 / Real.sqrt 3
  have huPos : 0 < u := by dsimp [u]; positivity
  have huSq : u ^ 2 = 1 / 3 := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have huLe : u ≤ 1 := by nlinarith [sq_nonneg (u - 1)]
  let a := Real.sqrt ((1 + u) / 2)
  let b := Real.sqrt ((1 - u) / 4)
  have ha : a ^ 2 = (1 + u) / 2 := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = (1 - u) / 4 := Real.sq_sqrt (by linarith)
  have hab : (2 * a * b) ^ 2 = 1 / 3 := by
    rw [mul_pow, mul_pow, ha, hb]
    nlinarith
  have hz : a ^ 2 - b ^ 2 - b ^ 2 = u := by linarith
  exact ⟨a, b, b, by linarith, hab, hab, by rw [hz, huSq]⟩

open Matrix Complex
open scoped Matrix

-- Check the coordinate interpretation against the Pauli matrices used for QI-24.
private def qubitPauliSpinor (a b c : ℝ) : Fin 2 → ℂ := ![(a : ℂ), (b : ℂ) + (c : ℂ) * I]

private theorem qubitPauliSpinor_norm (a b c : ℝ) :
    star (qubitPauliSpinor a b c) ⬝ᵥ qubitPauliSpinor a b c = ((a ^ 2 + b ^ 2 + c ^ 2 : ℝ) : ℂ) := by
  simp [qubitPauliSpinor, dotProduct, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]

private theorem qubitPauliSpinor_x (a b c : ℝ) :
    star (qubitPauliSpinor a b c) ⬝ᵥ (sdPauliX *ᵥ qubitPauliSpinor a b c) = ((2 * a * b : ℝ) : ℂ) := by
  simp [qubitPauliSpinor, sdPauliX, dotProduct, mulVec, Fin.sum_univ_two]
  ring

private theorem qubitPauliSpinor_y (a b c : ℝ) :
    star (qubitPauliSpinor a b c) ⬝ᵥ (sdPauliY *ᵥ qubitPauliSpinor a b c) = ((2 * a * c : ℝ) : ℂ) := by
  simp [qubitPauliSpinor, sdPauliY, dotProduct, mulVec, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]

private theorem qubitPauliSpinor_z (a b c : ℝ) :
    star (qubitPauliSpinor a b c) ⬝ᵥ (sdPauliZ *ᵥ qubitPauliSpinor a b c) = ((a ^ 2 - b ^ 2 - c ^ 2 : ℝ) : ℂ) := by
  simp [qubitPauliSpinor, sdPauliZ, dotProduct, mulVec, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem qubitPauliSpinor_witness :
    ∃ ψ : Fin 2 → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
      (star ψ ⬝ᵥ (sdPauliX *ᵥ ψ)) ^ 2 = (1 / 3 : ℂ) ∧
      (star ψ ⬝ᵥ (sdPauliY *ᵥ ψ)) ^ 2 = (1 / 3 : ℂ) ∧
      (star ψ ⬝ᵥ (sdPauliZ *ᵥ ψ)) ^ 2 = (1 / 3 : ℂ) := by
  obtain ⟨a, b, c, hn, hx, hy, hz⟩ := qubit_equal_squared_pauli_witness
  refine ⟨qubitPauliSpinor a b c, ?_, ?_, ?_, ?_⟩
  · rw [qubitPauliSpinor_norm, hn]; norm_num
  · rw [qubitPauliSpinor_x]
    rw [← Complex.ofReal_pow, hx]
    norm_num
  · rw [qubitPauliSpinor_y]
    rw [← Complex.ofReal_pow, hy]
    norm_num
  · rw [qubitPauliSpinor_z]
    rw [← Complex.ofReal_pow, hz]
    norm_num

end Coelestis.QuantumInformation
