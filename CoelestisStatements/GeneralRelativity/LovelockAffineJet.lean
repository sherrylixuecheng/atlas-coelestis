import Mathlib

/-!
# GR-15 · Dimension four forces affine second-jet dependence under the triple-index rule

Along a line of metric second jets the Hessian of one output component
contracts ten-index coefficients with the direction twice. Assume the
normal-tensor rule that a component with any index appearing at least
three times vanishes. Pigeonholing and two mean-value arguments then
exclude nonlinear dependence along every such line. Deriving the rule
from naturality and the divergence identity, and classifying the surviving
linear tensors, remain separate steps.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.GeneralRelativity

/-- Two output indices plus two four-slot jet variations exceed 2 × 4. -/
theorem lovelock_ten_slot_zero (T : (Fin 10 → Fin 4) → ℝ)
    (hr : ∀ i : Fin 10 → Fin 4, ∀ y : Fin 4,
      2 < (Finset.univ.filter fun j => i j = y).card → T i = 0)
    (i : Fin 10 → Fin 4) : T i = 0 := by
  sorry

/-- Integrate the vanishing Hessian along an arbitrary fixed jet line. -/
theorem lovelock_affine_jet_line (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f))
    (T : ℝ → (Fin 10 → Fin 4) → ℝ) (w : (Fin 10 → Fin 4) → ℝ)
    (hr : ∀ t (i : Fin 10 → Fin 4) (y : Fin 4),
      2 < (Finset.univ.filter fun j => i j = y).card → T t i = 0)
    (he : ∀ t, deriv (deriv f) t = ∑ i, T t i * w i)
    (t : ℝ) : f t = f 0 + t * deriv f 0 := by
  sorry

end Coelestis.GeneralRelativity
