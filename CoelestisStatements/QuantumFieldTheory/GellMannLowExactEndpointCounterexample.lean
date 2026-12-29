import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Exact Gell–Mann–Low endpoint counterexample (QF-85)

In units with ħ = 1, use the coordinate swap on ℂ × ℂ as the Hamiltonian, the
first coordinate as the reference functional, and zero as the free energy.
The overlap is identically one. At unit coupling the normalized state is
always (1, 0), while i ε times its coupling derivative is (0, 1) for every
positive ε. This gives the exact endpoint switching identity and a
convergent normalized state whose limit fails the eigenvalue equation.

The example concerns the unit-coupling identity in
`gellMannLow_endpoint_eigenvector`. The oscillatory example treats state
convergence alone, and the shape equivalence characterizes the residual
without constructing this endpoint family. Incoming Schrödinger dynamics
and the gapped adiabatic theorem are outside the scope of this construction.
Written by GPT-6.2 Sol medium.
-/

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- The two-coordinate swap Hamiltonian. -/
noncomputable def gellMannLowEndpointSwap : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

/-- An affine overlap-normalized state with second coordinate `-i (g - 1) / ε`. -/
noncomputable def gellMannLowEndpointAffineState (ε g : ℝ) : ℂ × ℂ :=
  (1, (g - 1) • (-Complex.I / (ε : ℂ)))

/-- The coupling derivative, shared by the normalized and raw states. -/
noncomputable def gellMannLowEndpointAffineDerivative (ε : ℝ) : ℂ × ℂ :=
  (0, -Complex.I / (ε : ℂ))

/-- The exact endpoint assumptions `hEndpoint` and `hLimit` hold, but the
scaled shape derivative fails to decay and the limiting eigenvalue equation fails. -/
theorem gellMannLow_exactEndpoint_counterexample :
    let H := gellMannLowEndpointSwap
    let reference := ContinuousLinearMap.fst ℂ ℂ ℂ
    let freeEnergy : ℂ := 0
    let overlap : ℝ → ℝ → ℂ := fun _ _ => 1
    let normalized := gellMannLowEndpointAffineState
    let overlapDeriv : ℝ → ℂ := fun _ => 0
    let shapeDeriv := gellMannLowEndpointAffineDerivative
    let rawDeriv := shapeDeriv
    let limitState : ℂ × ℂ := (1, 0)
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      overlap ε 1 ≠ 0 ∧ reference (normalized ε 1) = 1 ∧
      HasDerivAt (overlap ε) (overlapDeriv ε) 1 ∧
      HasDerivAt (normalized ε) (shapeDeriv ε) 1 ∧
      HasDerivAt (fun g => overlap ε g • normalized ε g) (rawDeriv ε) 1 ∧
      (Complex.I * (ε : ℂ)) • rawDeriv ε =
        H (overlap ε 1 • normalized ε 1) - freeEnergy • (overlap ε 1 • normalized ε 1)) ∧
    Tendsto (fun ε => normalized ε 1) (𝓝[>] (0 : ℝ)) (𝓝 limitState) ∧
    ¬ Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) • shapeDeriv ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    H limitState ≠ reference (H limitState) • limitState := by
  sorry

end Coelestis.QuantumFieldTheory
