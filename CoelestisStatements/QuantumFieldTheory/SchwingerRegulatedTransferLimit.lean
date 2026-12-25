import CoelestisStatements.QuantumFieldTheory.SchwingerTransferLimit
import CoelestisStatements.QuantumFieldTheory.SchwingerRegulatorRemoval
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QF-03 · Pauli parameter integral with photon mass and spacelike transfer

With photon mass `λ`, spacelike transfer `t = -q² ≥ 0` and pole mass `m > 0`, the
one-loop Pauli parameter integral has the Feynman-parameter denominator
`(1-z)² m² + x(1-z-x) t + z λ²`. Here `z` is the photon parameter and `x`,
`1-z-x` are the fermion parameters. At `λ = 0` it is the massless-photon
integral of `SchwingerTransferLimit`. At `t = 0` it is the regulated double
integral of QF-122.

Rescaling the inner fermion parameter gives a kernel on the unit square. On the
square it is bounded above by `z m²/(m² + s(1-s)t)`. It is bounded below by the
product of `m²/(m² + s(1-s)t)` and half the QF-122 weight. Integrating
these bounds, and using QF-122's photon-mass removal, gives:
* for fixed `t ≥ 0`, removing the photon mass (`λ → 0⁺`) yields the
  massless-photon integral, because the Pauli form factor is infrared finite;
* the joint limit `(t, λ) → (0⁺, 0⁺)` is Schwinger's `alpha/(2π)`, so the
  iterated limits in either order agree with it.

At fixed `λ > 0` the denominator is at least `min(m², λ²)/2` on the simplex for
every `t ≥ 0`. So the integral is continuous in `t` at `t = 0`, where it is
QF-122's double integral; its photon-mass limit is then `alpha/(2π)`. This is
the static order of limits: first `t → 0⁺`, then `λ → 0⁺`.

Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- One-loop Pauli parameter integral with photon mass `lam` at spacelike transfer `t`. -/
noncomputable def schwingerPauliRegIntegral (alpha m t lam : ℝ) : ℝ :=
  (alpha / Real.pi) *
    (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2))

/-- At zero photon mass the integral is the massless-photon transfer integral. -/
theorem schwinger_pauli_reg_integral_zero_mass (alpha m t : ℝ) :
    schwingerPauliRegIntegral alpha m t 0 = schwingerPauliTransferIntegral alpha m t :=
  sorry

/-- At zero transfer the integral is the regulated double integral of QF-122. -/
theorem schwinger_pauli_reg_integral_zero_transfer (alpha m lam : ℝ) :
    schwingerPauliRegIntegral alpha m 0 lam =
      alpha / Real.pi * (∫ z in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1 - z),
        (m ^ 2 * (1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + z * lam ^ 2)) :=
  sorry

/-- Photon-mass removal at fixed spacelike transfer: the Pauli integral is
infrared finite and tends to the massless-photon integral. -/
theorem schwinger_pauli_reg_photon_mass_removal (alpha m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    Tendsto (schwingerPauliRegIntegral alpha m t) (𝓝[>] 0)
      (𝓝 (schwingerPauliTransferIntegral alpha m t)) :=
  sorry

/-- Joint limit: as the transfer and the photon mass both tend to zero, the
regulated Pauli integral tends to Schwinger's `alpha/(2π)`. -/
theorem schwinger_pauli_reg_joint_limit (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => schwingerPauliRegIntegral alpha m p.1 p.2)
      ((𝓝[≥] 0) ×ˢ (𝓝[>] 0)) (𝓝 (alpha / (2 * Real.pi))) :=
  sorry

/-- Continuity in the transfer at fixed positive photon mass: the regulated
Pauli integral tends to its zero-transfer value as `t → 0⁺`. -/
theorem schwinger_pauli_reg_transfer_continuity (alpha m lam : ℝ) (hm : 0 < m)
    (hlam : 0 < lam) :
    Tendsto (fun t => schwingerPauliRegIntegral alpha m t lam) (𝓝[≥] 0)
      (𝓝 (schwingerPauliRegIntegral alpha m 0 lam)) :=
  sorry

/-- Static order of limits: at zero transfer, removing the photon mass gives
Schwinger's `alpha/(2π)` (QF-122). -/
theorem schwinger_pauli_reg_static_mass_removal (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (fun lam => schwingerPauliRegIntegral alpha m 0 lam) (𝓝[>] 0)
      (𝓝 (alpha / (2 * Real.pi))) :=
  sorry

end Coelestis.QuantumFieldTheory
