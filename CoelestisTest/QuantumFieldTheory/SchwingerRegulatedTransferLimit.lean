import Coelestis.QuantumFieldTheory.SchwingerRegulatedTransferLimit

/-!
Tests for `SchwingerRegulatedTransferLimit`: the known answer at zero mass and
zero transfer, the link to QF-122's double-integral limit, and both iterated
limits with concrete parameters.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Known answer: at zero photon mass, zero transfer and unit mass the
integral is `alpha/(2π)`. -/
example (alpha : ℝ) : schwingerPauliRegIntegral alpha 1 0 0 = alpha / (2 * Real.pi) := by
  rw [schwinger_pauli_reg_integral_zero_mass, schwinger_pauli_transfer_integral_zero]
  exact schwinger_pauli_parameter_integral alpha 1 one_pos

/-- At zero transfer the photon-mass limit is QF-122's double-integral limit. -/
example (alpha : ℝ) :
    Tendsto (fun lam => schwingerPauliRegIntegral alpha 2 0 lam) (𝓝 0)
      (𝓝 (alpha / (2 * Real.pi))) := by
  simp_rw [schwinger_pauli_reg_integral_zero_transfer]
  exact schwinger_double_parameter_mass_removal alpha 2 two_pos

/-- First iterated limit with `m = 1`: remove the photon mass at `t = 3`. -/
example : Tendsto (schwingerPauliRegIntegral 1 1 3) (𝓝[>] 0)
    (𝓝 (schwingerPauliTransferIntegral 1 1 3)) :=
  schwinger_pauli_reg_photon_mass_removal 1 1 3 one_pos (by norm_num)

/-- Second iterated limit: after removing the photon mass, `t → 0⁺` gives
`alpha/(2π)`, the same value as the joint limit. -/
example (alpha : ℝ) :
    Tendsto (fun t => schwingerPauliRegIntegral alpha 1 t 0) (𝓝[≥] 0)
      (𝓝 (alpha / (2 * Real.pi))) := by
  simp_rw [schwinger_pauli_reg_integral_zero_mass]
  exact schwinger_pauli_transfer_limit alpha 1 one_pos

/-- The joint limit restricted to the diagonal `t = λ²` (a concrete path). -/
example (alpha : ℝ) :
    Tendsto (fun lam => schwingerPauliRegIntegral alpha 1 (lam ^ 2) lam) (𝓝[>] 0)
      (𝓝 (alpha / (2 * Real.pi))) := by
  have hsq : Tendsto (fun lam : ℝ => lam ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[≥] (0 : ℝ)) := by
    have h : Tendsto (fun lam : ℝ => lam ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (h.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun lam => sq_nonneg lam)
  have hpath : Tendsto (fun lam : ℝ => (lam ^ 2, lam)) (𝓝[>] (0 : ℝ))
      ((𝓝[≥] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) :=
    hsq.prodMk tendsto_id
  exact Tendsto.comp (f := fun lam : ℝ => (lam ^ 2, lam))
    (g := fun p : ℝ × ℝ => schwingerPauliRegIntegral alpha 1 p.1 p.2)
    (schwinger_pauli_reg_joint_limit alpha 1 one_pos) hpath

/-- Static order with concrete parameters: at `m = 1`, `λ = 1/2`, the integral is
continuous in the transfer at `t = 0`. -/
example (alpha : ℝ) :
    Tendsto (fun t => schwingerPauliRegIntegral alpha 1 t (1 / 2)) (𝓝[≥] 0)
      (𝓝 (schwingerPauliRegIntegral alpha 1 0 (1 / 2))) :=
  schwinger_pauli_reg_transfer_continuity alpha 1 (1 / 2) one_pos (by norm_num)

/-- Static order: the zero-transfer value tends to `alpha/(2π)` as `λ → 0⁺`. -/
example : Tendsto (fun lam => schwingerPauliRegIntegral 3 2 0 lam) (𝓝[>] 0)
    (𝓝 (3 / (2 * Real.pi))) :=
  schwinger_pauli_reg_static_mass_removal 3 2 two_pos

end Coelestis.QuantumFieldTheory
