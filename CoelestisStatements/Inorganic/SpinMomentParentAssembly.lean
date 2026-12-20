import CoelestisStatements.Inorganic.SpinOnlyMagneticMoment
import Mathlib
set_option autoImplicit false
namespace Coelestis.Inorganic
theorem spin_moment_parent_assembly (n : ℕ) {S g μB : ℝ}
    (hSpin : 2 * S = n) (hg : 0 ≤ g) (hμB : 0 ≤ μB) (hLandé : g = 2) :
    (spinEffectiveMoment n g μB = g * μB * Real.sqrt (S * (S + 1))) ∧
      spinEffectiveMoment n g μB = Real.sqrt ((n : ℝ) * (n + 2)) * μB := by
  exact ⟨spin_effective_moment n hSpin hg hμB,
    spin_only_effective_moment n hLandé hμB⟩
end Coelestis.Inorganic
