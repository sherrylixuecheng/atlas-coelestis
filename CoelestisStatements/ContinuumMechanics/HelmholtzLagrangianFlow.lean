import CoelestisStatements.ContinuumMechanics.HelmholtzEulerVorticity

/-!
# FL-07 · Lagrangian flow map of a C¹ velocity field and Helmholtz's first theorem

**Theory.** The material statements of Helmholtz's vortex theorems need a Lagrangian flow map
`X(t, a)` with `X(0, a) = a` and `∂ₜX = u(t, X)`, its spatial derivative `F = ∂ₐX` and the
Jacobian (variational) equation `∂ₜF = (∇u)(t, X) F`. This module derives these flow-map facts
from the velocity field instead of assuming them, and feeds them into Cauchy's vorticity
formula and the transport of vortex lines (Helmholtz's first theorem).

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C¹ on all of space-time, with
spatial gradient bounded by a constant `K` (`hK`), so that each `U(t, ·)` is globally
`K`-Lipschitz and particle paths exist for all times. For the vorticity statements `U` is C²
and satisfies the Euler equations with a gradient acceleration `uₜ + (u·∇)u = −∇Q`, `Q` of class
C² (`hEuler`, as in `HelmholtzEulerVorticity`). Existence or regularity of Euler solutions is not
derived: the Euler solution `U` is the given input.

**Derived here.**
* `exists_global_integral_curve`: global Picard–Lindelöf for a jointly continuous field that is
  globally `K`-Lipschitz in space (Mathlib's local theorem applied to a clipped field, with a
  Grönwall a-priori bound in both time directions, and gluing by uniqueness).
* `lagrangian_flow_of_lipschitz_velocity`: existence and uniqueness of the flow map; for every
  `t`, differentiability of `X(t, ·)` with derivative `F t a`; the Jacobian equation with
  `F 0 a = id`. The derivative is the solution of the variational equation and the first-order
  remainder is controlled by Grönwall's inequality for approximate trajectories, using uniform
  continuity of `∇u` on a compact neighbourhood of the trajectory.
* `helmholtz_cauchy_vorticity_of_C1_flow`: for any flow map with these properties (joint C² of
  `X` is not needed), `det F · ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial
  vorticity are carried to curves tangent to the current vorticity.
* `helmholtz_vortex_lines_of_lipschitz_velocity`: the same conclusion with the flow map derived,
  so no flow-map hypothesis remains.

**Proof sketch.** Clip the field to a large cube so that Mathlib's `IsPicardLindelof` applies on
`[-T, T]`; a Grönwall bound shows the solution never reaches the clipping. The variational
solutions for the basis vectors assemble `F`. For `t ≥ 0`, `X(t, a + k)` and `X(t, a) + F t a k`
are an exact and an approximate trajectory with defect `o(‖k‖)`; negative times follow by time
reflection. Cauchy's formula then follows as in `HelmholtzEulerVorticity`, from Jacobi's formula,
the derived stretching law along particle paths and linear-ODE uniqueness.

**Not covered.** Existence or regularity of Euler solutions; velocity fields without a global
gradient bound (finite-time escape of particle paths); joint C² regularity of the derived flow
map, which the flux and Reynolds theorems in `HelmholtzEulerVorticity` and FL-25 still take as a
hypothesis; viscous or baroclinic flow.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Metric Filter Asymptotics Coelestis.Plasma
open scoped NNReal Topology Matrix

local notation "R3" => (Fin 3 → ℝ)

/-- **Global Picard–Lindelöf** for a time-dependent field on ℝ³ that is jointly continuous and
globally `K`-Lipschitz in space: there is an integral curve through `x₀` at time `0`, defined
for all times. -/
theorem exists_global_integral_curve (v : ℝ → R3 → R3) (K : ℝ≥0)
    (hvc : Continuous (Function.uncurry v)) (hLip : ∀ t, LipschitzWith K (v t)) (x₀ : R3) :
    ∃ α : ℝ → R3, α 0 = x₀ ∧ ∀ t, HasDerivAt α (v t (α t)) t := by
  sorry

/-- **Lagrangian flow map of a C¹ velocity field with bounded spatial gradient** (derived from
Picard–Lindelöf and Grönwall). There is a flow map `X` with `X(0, a) = a` and `∂ₜX = u(t, X)`
for all times; it is unique; each `X(t, ·)` is differentiable with derivative `F t a`; and `F`
solves the Jacobian (variational) equation `∂ₜF = (∇u)(t, X) F` with `F 0 a = id`. -/
theorem lagrangian_flow_of_lipschitz_velocity (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) ∧
      (∀ Y : ℝ × R3 → R3, (∀ a, Y (0, a) = a) →
        (∀ t a, HasDerivAt (fun s => Y (s, a)) (U (t, Y (t, a))) t) → Y = X) := by
  sorry

/-- **Cauchy's vorticity formula and Helmholtz's first theorem for a C¹ flow map.** For Euler flow
with a gradient acceleration and any flow map `X` whose spatial derivative `F` solves the
Jacobian equation, `det F · ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial
vorticity are carried to curves tangent to the current vorticity. Joint C² regularity of `X` is
not required. -/
theorem helmholtz_cauchy_vorticity_of_C1_flow (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hzero : ∀ a, X (0, a) = a)
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFX : ∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    (F t a).det • eulerVorticity U (t, X (t, a)) = F t a (eulerVorticity U (0, a)) ∧
      HasDerivAt (fun y => X (t, γ y))
        ((σ s * (F t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := by
  sorry

/-- **Helmholtz's first theorem with the Lagrangian flow derived.** For a C² Euler flow with a
gradient acceleration whose spatial velocity gradient is bounded, the (unique) flow map and its
spatial derivative exist, and they satisfy Cauchy's formula `det F · ω(t, X) = F ω(0, a)` and the
transport of vortex lines. No flow-map hypothesis is assumed. -/
theorem helmholtz_vortex_lines_of_lipschitz_velocity (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a, (F t a).det • eulerVorticity U (t, X (t, a)) = F t a (eulerVorticity U (0, a))) ∧
      ∀ (t : ℝ) (γ : ℝ → R3) (σ : ℝ → ℝ),
        (∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) →
        ∀ s, HasDerivAt (fun y => X (t, γ y))
          ((σ s * (F t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := by
  sorry

end Coelestis.ContinuumMechanics
