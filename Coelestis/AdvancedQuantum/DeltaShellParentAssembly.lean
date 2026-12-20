import Coelestis.AdvancedQuantum.DeltaShellBoundThreshold
set_option autoImplicit false
namespace Coelestis.AdvancedQuantum
/-- Human reference: the s-wave delta-shell matching and threshold are the
standard bound-state calculation; see Newton, *Scattering Theory of Waves and
Particles*, https://doi.org/10.1007/978-3-642-88028-8. -/
theorem delta_shell_parent_threshold (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    ((∃! κ : ℝ, 0 < κ ∧ deltaShellJump a g κ = 0) ↔ 1 < g * a) ∧
      ((deriv (fun _ : ℝ => a) a - deriv (fun x : ℝ => x) a = -g * a) ↔ g * a = 1) :=
  ⟨delta_shell_positive_rate_exists_unique a g ha hg, delta_shell_zero_energy_threshold a g⟩
end Coelestis.AdvancedQuantum
