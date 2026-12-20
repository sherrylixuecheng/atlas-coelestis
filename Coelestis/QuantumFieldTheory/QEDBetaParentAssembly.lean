import Coelestis.QuantumFieldTheory.QEDVacuumPolarizationBeta
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-- Human reference: Schwinger's one-loop charge renormalization, Phys. Rev.
82 (1951), 664, https://doi.org/10.1103/PhysRev.82.664. -/
theorem qed_beta_parent_assembly (e₀ t : ℝ) (hBranch : 0 < e₀⁻¹^2 - qedPolarizationLog t) :
    HasDerivAt (qedOneLoopCharge e₀) ((qedOneLoopCharge e₀ t)^3 / (12 * Real.pi^2)) t ∧
      0 < qedOneLoopCharge e₀ t :=
  ⟨qed_one_loop_beta e₀ t hBranch, qed_one_loop_charge_pos e₀ t hBranch⟩
end Coelestis.QuantumFieldTheory
