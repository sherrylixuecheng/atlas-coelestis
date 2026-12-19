import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KN-28 · Fast competitive binding with explicit occupancy dynamics

Two substrate concentrations are held fixed during the binding layer.
Their pseudo-first-order association rates a,b and dissociation rates
c,d are positive, and the two complexes share a fixed total enzyme pool.
The unique explicit steady occupancies agree with rapid-equilibrium
elimination. Deviations satisfy a strict quadratic dissipation identity.
This fixed-substrate layer does not prove convergence of the coupled
branching network.
-/
namespace Coelestis.Kinetics

/-- The two competitive complexes at fixed substrate have a unique physical
bound-state solution, with strictly positive free and bound concentrations. -/
theorem competitive_binding_equilibrium {a b c d Et : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hEt : 0 < Et) :
    let e := Et / (1 + a / c + b / d)
    0 < e ∧ 0 < a / c * e ∧ 0 < b / d * e ∧
    a * e = c * (a / c * e) ∧ b * e = d * (b / d * e) ∧
    e + a / c * e + b / d * e = Et ∧
    ∀ f x y : ℝ, a * f = c * x → b * f = d * y → f + x + y = Et →
      f = e ∧ x = a / c * e ∧ y = b / d * e := by
  sorry

/-- Strict dissipation of the squared deviations from binding equilibrium,
weighted by the two association rates. -/
theorem competitive_binding_dissipation {a b c d x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : x ≠ 0 ∨ y ≠ 0) :
    2 * b * x * (-(a + c) * x - a * y) + 2 * a * y * (-b * x - (b + d) * y) =
      -(2 * a * b * (x + y) ^ 2 + 2 * b * c * x ^ 2 + 2 * a * d * y ^ 2) ∧
    2 * b * x * (-(a + c) * x - a * y) + 2 * a * y * (-b * x - (b + d) * y) < 0 := by
  sorry

end Coelestis.Kinetics
