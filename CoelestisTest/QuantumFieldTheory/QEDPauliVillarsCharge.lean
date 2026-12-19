import Coelestis.QuantumFieldTheory.QEDPauliVillarsCharge

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example (M : ℝ) : qedPVRunningCharge 2 0 M = 2 :=
  qed_pv_running_charge_reference (by norm_num) M

example : Tendsto (qedPVRunningCharge 1 0) atTop (𝓝 1) ∧
    HasDerivAt (qedOneLoopCharge 1) (1 / (12 * Real.pi ^ 2)) 0 := by
  have hLog : qedPolarizationLog 0 = 0 := by rw [qed_polarization_log_eval, zero_div]
  have h : 0 < (1 : ℝ)⁻¹ ^ 2 - qedPolarizationLog 0 := by rw [hLog]; norm_num
  have hCharge : qedOneLoopCharge 1 0 = 1 := by simp [qedOneLoopCharge, hLog]
  obtain ⟨_, hLimit, hDeriv⟩ := qed_pv_charge_limit_beta 1 0 h
  rw [hCharge] at hLimit hDeriv
  exact ⟨hLimit, by simpa using hDeriv⟩

end Coelestis.QuantumFieldTheory
