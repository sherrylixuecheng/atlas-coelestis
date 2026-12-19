import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# First-order adiabatic action in a regular one-degree-of-freedom chart (CM-23)

Use a given canonical action-angle chart and a real lift of the angle. The slow coordinate
satisfies `s(t) = s(0) + ε t`.
For a Hamiltonian of the form `H₀(I,s) + ε K(I,θ,s)`, the velocities are
`I' = ε f`, `θ' = ω + ε g`, `s' = ε`, with `f = -∂θ K`, `ω = ∂I H₀`
and `g = ∂I K`. The normalized frozen action is `I = (2π)⁻¹ ∮ p dq`.

The chart, trajectory and a bounded differentiable correction `Q` solving the first-order
equation `ω ∂θ Q = f` are supplied. For differentiable periodic `K` and smooth nonvanishing
`ω` independent of the angle, the intended correction is `Q = -K/ω`. The correction changes
the action derivative to order `ε²`; a derivative bound and endpoint estimates yield an
explicit drift bound uniform up to time `T/ε`. The theorem is conditional on these chart
data and bounds. It does not construct the chart, establish its validity up to the target
time, or treat separatrix crossings.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- Subtracting the first-order correction bounds the action drift over a fixed
interval in slow time. The constants `B` and `M` respectively bound the correction and its
directional derivative along the slow part of the velocity. -/
theorem adiabatic_action_drift
    (z : ℝ → ℝ × ℝ × ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (ω : ℝ × ℝ → ℝ)
    (Q : ℝ × ℝ × ℝ → ℝ) (DQ : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ))
    {ε T B M t : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (ht : t ∈ Icc 0 (T / ε))
    (hFlow : ∀ u ∈ Icc 0 t, HasDerivAt z
      (ε * f (z u), ω ((z u).1, (z u).2.2) + ε * g (z u), ε) u)
    (hQ : ∀ u ∈ Icc 0 t, HasFDerivAt Q (DQ (z u)) (z u))
    (hFast : ∀ u ∈ Icc 0 t, DQ (z u) (0, ω ((z u).1, (z u).2.2), 0) = f (z u))
    (hSize : ∀ u ∈ Icc 0 t, |Q (z u)| ≤ B)
    (hSlow : ∀ u ∈ Icc 0 t, |DQ (z u) (f (z u), g (z u), 1)| ≤ M) :
    |(z t).1 - (z 0).1| ≤ ε * (2 * B + M * T) := by
  sorry

end Coelestis.ClassicalMechanics
