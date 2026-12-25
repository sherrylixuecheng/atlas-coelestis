import Coelestis.QuantumFieldTheory.SchwingerTransferLimit

/-!
Tests for `SchwingerTransferLimit`: known answers at zero transfer and for
a concrete mass, and the factorized kernel at positive transfer.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Known answer: at zero transfer and unit mass the integral is `alpha/(2π)`. -/
example (alpha : ℝ) : schwingerPauliTransferIntegral alpha 1 0 = alpha / (2 * Real.pi) := by
  rw [schwinger_pauli_transfer_integral_zero]
  exact schwinger_pauli_parameter_integral alpha 1 one_pos

/-- Known answer: at zero transfer the factorized kernel is one, for any positive mass. -/
example (m : ℝ) (hm : 0 < m) :
    (∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * 0)) = 1 := by
  have hm2 : m ^ 2 ≠ 0 := by positivity
  simp [hm2]

/-- At positive transfer `t = 4` with `m = 1` and `alpha = 2π`, the factorized
form is the kernel `∫₀¹ 1/(1 + 4s(1-s)) ds`. -/
example : schwingerPauliTransferIntegral (2 * Real.pi) 1 4 =
    ∫ s in (0 : ℝ)..1, (1 : ℝ) ^ 2 / (1 ^ 2 + s * (1 - s) * 4) := by
  rw [schwinger_pauli_transfer_integral_eq _ _ _ one_pos (by norm_num)]
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  congr 1
  ext s
  ring

/-- The limit statement applies with a concrete mass. -/
example : Tendsto (schwingerPauliTransferIntegral 1 2) (𝓝[≥] 0) (𝓝 (1 / (2 * Real.pi))) :=
  schwinger_pauli_transfer_limit 1 2 two_pos

end Coelestis.QuantumFieldTheory
