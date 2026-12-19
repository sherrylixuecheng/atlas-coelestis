import Mathlib
import CoelestisStatements.AdvancedQuantum.DeltaShellBoundThreshold

/-!
# QA-07 · Levinson phase for the attractive radial delta shell

The Dirichlet half-line regular solution with an attractive derivative jump
has dimensionless momentum t = k a and strength b = g a. Matching its value
and derivative gives the exterior sine and cosine coefficients. Their upper
half-plane direction is a continuous phase on t > 0. The phase tends to zero
at high energy, and at threshold to zero, π/2 or π, according to the bound
rate and zero-energy resonance count. This is the single-shell s-wave model.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology Classical

namespace Coelestis.AdvancedQuantum

noncomputable def deltaShellPhaseX (b t : ℝ) : ℝ := 1 - b * Real.sinc (2 * t)

noncomputable def deltaShellPhaseY (b t : ℝ) : ℝ := b * t * Real.sinc t ^ 2

noncomputable def deltaShellPhaseAngle (x y : ℝ) : ℝ :=
  Real.arccos (x / Real.sqrt (x ^ 2 + y ^ 2))

noncomputable def deltaShellPhase (b t : ℝ) : ℝ :=
  deltaShellPhaseAngle (deltaShellPhaseX b t) (deltaShellPhaseY b t)

/-- Matching the exterior sine and cosine basis at the shell fixes both coefficients. -/
theorem delta_shell_positive_matching (b t x y : ℝ) (ht : 0 < t) :
    (x * Real.sin t + y * Real.cos t = Real.sin t ∧
      x * Real.cos t - y * Real.sin t = Real.cos t - (b / t) * Real.sin t) ↔
    x = deltaShellPhaseX b t ∧ y = deltaShellPhaseY b t := by
  sorry

/-- At positive momentum the matched exterior solution has this phase in its sine. -/
theorem delta_shell_phase_representation (b t q : ℝ) (hb : 0 < b) (ht : 0 < t) :
    deltaShellPhaseX b t * Real.sin q + deltaShellPhaseY b t * Real.cos q =
      Real.sqrt (deltaShellPhaseX b t ^ 2 + deltaShellPhaseY b t ^ 2) *
        Real.sin (q + deltaShellPhase b t) := by
  sorry



/-- The matched phase is continuous for every positive momentum. -/
theorem delta_shell_phase_continuous (b : ℝ) (hb : 0 < b) :
    ContinuousOn (deltaShellPhase b) (Ioi 0) := by
  sorry

/-- Levinson's count for the shell. A matched positive decay rate contributes π.
The matched bounded zero-energy profile contributes π/2. -/
theorem delta_shell_levinson (a g : ℝ) (ha : 0 < a) (hg : 0 < g) :
    Tendsto (deltaShellPhase (g * a)) atTop (𝓝 0) ∧
    Tendsto (deltaShellPhase (g * a)) (𝓝[>] (0 : ℝ))
      (𝓝 ((if ∃! κ : ℝ, 0 < κ ∧ deltaShellJump a g κ = 0 then Real.pi else 0) +
        (if g * a = 1 then Real.pi / 2 else 0))) := by
  sorry

end Coelestis.AdvancedQuantum
