import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Callan–Symanzik equation with one-loop running for a given beta function (QF-13)

Reading fixed by the project owner on 2026-12-18: QF-13 is the Callan–Symanzik
equation and the one-loop running of the coupling for a given beta function.

Setting. Logarithmic scale `t`, one real coupling `g(t)` and the one-loop beta
function `β(g) = b g³` with a given real coefficient `b`. External kinematics are
fixed and a renormalized scalar correlator is written `G(t, g)`; `z` is the logarithm
of the positive per-field normalization and `n` the number of fields.

Assumptions. On an interval `[a, c]` containing the reference scale `0`:
* the coupling obeys `dg/dt = b g³` with `g 0 = g₀`;
* `1 − 2 b g₀² t > 0` (the branch before the Landau pole);
* the bare correlator `exp(n z(t)) G(t, g(t))` is constant near every scale,
  with `z` and `G` differentiable there (as in QF-125).

Results.
* `oneLoopRunningCoupling_hasDerivAt`: `g₀ / √(1 − 2 b g₀² t)` solves the flow.
* `oneLoopRunningCoupling_unique`: every solution with the same initial value equals it
  on `[a, c]` (Lipschitz uniqueness for the cubic field on a bounded set).
* `callanSymanzik_oneLoopRunning`: along such a trajectory the coupling is the explicit
  one-loop running and the massless Callan–Symanzik equation holds with
  `β = b g(t)³`.

Proof sketch. The explicit derivative is the chain rule on `1 / √φ` with `φ` affine.
For uniqueness, both curves are continuous on the compact interval, hence bounded by some
`R`, and `x ↦ b x³` is `3 |b| R²`-Lipschitz on `[−R, R]`; Mathlib's ODE uniqueness on
`[0, c]` and `[a, 0]` closes it. The equation itself is QF-125
(`massless_callan_symanzik_of_fixed_bare`).

Not covered: deriving `b` from diagrams (the QED value `1/(12π²)` is a separate
version), mass-dependent and multi-coupling equations, higher loops, and deriving
bare-correlator invariance from a regulated theory.
-/

open Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- One-loop running coupling `g₀ / √(1 − 2 b g₀² t)` for `β(g) = b g³`. -/
noncomputable def oneLoopRunningCoupling (b g₀ t : ℝ) : ℝ :=
  g₀ / Real.sqrt (1 - 2 * b * g₀ ^ 2 * t)

/-- On the branch `1 − 2 b g₀² t > 0` the explicit running coupling solves
`dg/dt = b g³`. -/
theorem oneLoopRunningCoupling_hasDerivAt (b g₀ t : ℝ)
    (hBranch : 0 < 1 - 2 * b * g₀ ^ 2 * t) :
    HasDerivAt (oneLoopRunningCoupling b g₀)
      (b * oneLoopRunningCoupling b g₀ t ^ 3) t := by
  sorry

/-- Uniqueness of one-loop running: on an interval `[a, c]` around the reference scale on
which `1 − 2 b g₀² t > 0`, every solution of `dg/dt = b g³` with `g 0 = g₀` is the explicit
running coupling. -/
theorem oneLoopRunningCoupling_unique (b g₀ a c : ℝ) (g : ℝ → ℝ)
    (ha : a ≤ 0) (hc : 0 ≤ c)
    (hBranch : ∀ t ∈ Icc a c, 0 < 1 - 2 * b * g₀ ^ 2 * t)
    (hFlow : ∀ t ∈ Icc a c, HasDerivAt g (b * g t ^ 3) t)
    (hInit : g 0 = g₀) :
    ∀ t ∈ Icc a c, g t = oneLoopRunningCoupling b g₀ t := by
  sorry

/-- Callan–Symanzik equation with one-loop running for the given beta function
`β(g) = b g³`: along a trajectory with invariant bare correlator, the coupling is the
explicit one-loop running coupling and the massless Callan–Symanzik equation holds at every
scale of the interval with `β = b g(t)³`. -/
theorem callanSymanzik_oneLoopRunning (n : ℕ) (b g₀ a c bare : ℝ)
    (g z γ : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (DG : ℝ → (ℝ × ℝ) →L[ℝ] ℝ)
    (ha : a ≤ 0) (hc : 0 ≤ c)
    (hBranch : ∀ t ∈ Icc a c, 0 < 1 - 2 * b * g₀ ^ 2 * t)
    (hFlow : ∀ t ∈ Icc a c, HasDerivAt g (b * g t ^ 3) t)
    (hInit : g 0 = g₀)
    (hField : ∀ t ∈ Icc a c, HasDerivAt z (γ t) t)
    (hCorrelator : ∀ t ∈ Icc a c, HasFDerivAt G (DG t) (t, g t))
    (hFixedBare : ∀ t ∈ Icc a c,
      (fun s => Real.exp ((n : ℝ) * z s) * G (s, g s)) =ᶠ[𝓝 t] fun _ => bare) :
    ∀ t ∈ Icc a c, g t = oneLoopRunningCoupling b g₀ t ∧
      DG t (1, 0) + b * g t ^ 3 * DG t (0, 1) + (n : ℝ) * γ t * G (t, g t) = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
