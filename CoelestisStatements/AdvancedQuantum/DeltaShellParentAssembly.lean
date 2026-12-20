import CoelestisStatements.AdvancedQuantum.DeltaShellBoundThreshold
import Mathlib
set_option autoImplicit false
namespace Coelestis.AdvancedQuantum
theorem delta_shell_parent_threshold (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    ((∃! κ : ℝ, 0 < κ ∧ deltaShellJump a g κ = 0) ↔ 1 < g * a) ∧
      ((deriv (fun _ : ℝ => a) a - deriv (fun x : ℝ => x) a = -g * a) ↔ g * a = 1) := by
  exact ⟨deltaShell_positive_rate_exists_unique a g ha hg,
    deltaShell_zero_energy_threshold a g⟩
end Coelestis.AdvancedQuantum
