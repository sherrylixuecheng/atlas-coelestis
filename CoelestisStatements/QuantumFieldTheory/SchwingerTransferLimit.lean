import CoelestisStatements.QuantumFieldTheory.SchwingerPauliIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Basic

/-!
# QF-03 · Spacelike-transfer Pauli parameter integral and its zero-transfer limit

For a massless photon, positive pole mass `m` and spacelike momentum transfer
`t = -q² ≥ 0`, the one-loop Pauli parameter integral has the Feynman-parameter
denominator `(1-z)² m² + x(1-z-x) t`, where `z` is the photon parameter and
`x`, `1-z-x` are the fermion parameters. At `t = 0` this is the static
integral of QF-67.

Rescaling the inner fermion parameter by the length `1-z` of its interval
removes `z` from the denominator. The double integral then factorizes as
`alpha/(2π)` times `∫₀¹ m²/(m² + s(1-s)t) ds`. That kernel lies between
`m²/(m² + t/4)` and `1`, so the integral tends to the static value as
`t → 0⁺`. QF-67 evaluates the static value as `alpha/(2π)`.

Not covered: the projection of this integral from the QED vertex (see the
QF-03 assembly), timelike transfer, and the photon-mass regulator (QF-122).
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- One-loop Pauli parameter integral at spacelike transfer `t = -q²`, with a
massless photon. At `t = 0` it is `schwingerPauliParameterIntegral`. -/
noncomputable def schwingerPauliTransferIntegral (alpha m t : ℝ) : ℝ :=
  (alpha / Real.pi) *
    (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t))

/-- At zero transfer the integral is the static Pauli integral of QF-67. -/
theorem schwinger_pauli_transfer_integral_zero (alpha m : ℝ) :
    schwingerPauliTransferIntegral alpha m 0 = schwingerPauliParameterIntegral alpha m :=
  sorry

/-- Rescaling the fermion parameter factorizes the integral into the Schwinger
coefficient times the transfer kernel `∫₀¹ m²/(m² + s(1-s)t) ds`. -/
theorem schwinger_pauli_transfer_integral_eq (alpha m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    schwingerPauliTransferIntegral alpha m t =
      alpha / (2 * Real.pi) * ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t) :=
  sorry

/-- The Pauli parameter integral tends to Schwinger's `alpha/(2π)` as the
spacelike transfer tends to zero; the static value is QF-67. -/
theorem schwinger_pauli_transfer_limit (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (schwingerPauliTransferIntegral alpha m) (𝓝[≥] 0) (𝓝 (alpha / (2 * Real.pi))) :=
  sorry

end Coelestis.QuantumFieldTheory
