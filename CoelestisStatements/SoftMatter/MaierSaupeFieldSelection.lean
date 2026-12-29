import CoelestisStatements.SoftMatter.MaierSaupeFieldConvergence
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# PS-91 · Selection of the least positive Maier–Saupe fixed point

In the signed scalar model, the normalized isotropic quadrupole moment
vanishes and its second moment is 1/5. Differentiating the actual angular
Gibbs update at zero gives slope 1/(10b), where b is the inverse coupling
in the existing field equation. On the strong-coupling side b < 1/10 this
slope exceeds one. Each sufficiently small positive seed therefore grows
on its first step, and the order-preserving iteration converges by PS-90.
Every positive fixed point is an upper bound for such an orbit, so all
these seeds converge to the least positive fixed point.

This is a statement about the given signed uniaxial iteration. It makes
no free-energy minimizer or dynamical stability claim for the full
orientational model. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- The actual angular Gibbs update fixes zero and has its isotropic slope
set by the second quadrupole moment. -/
theorem maierSaupe_field_update_isotropic_response (b : ℝ) (hb : 0 < b) :
    maierSaupeFieldUpdate b 0 = 0 ∧
      HasDerivAt (maierSaupeFieldUpdate b) (1 / (10 * b)) 0 := by
  sorry

/-- Above the isotropic coupling threshold, every sufficiently small positive
seed converges to the same least positive self-consistent field. -/
theorem maierSaupe_small_positive_seed_selects_least (b : ℝ) (hb : 0 < b) (hSpin : b < 1 / 10) :
    ∃ ε > 0, ∃ y : ℝ,
      IsLeast {z : ℝ | 0 < z ∧ maierSaupeFieldUpdate b z = z} y ∧
        ∀ x ∈ Ioo 0 ε, Tendsto (fun n : ℕ => (maierSaupeFieldUpdate b)^[n] x)
          atTop (𝓝 y) := by
  sorry

end Coelestis.SoftMatter
