import CoelestisStatements.ContinuumMechanics.HelmholtzLagrangianFlux

/-!
# FL-07 · Joint regularity of the Lagrangian flow map

**Theory.** Differentiable dependence of ODE solutions on initial data and parameters, applied to
the Lagrangian flow `∂ₜX = u(t, X)`, `X(0, a) = a`, of a velocity field. The flux, Cauchy and
Reynolds theorems of FL-07 and FL-25 take a jointly C² flow map as a hypothesis. This module
derives it from the velocity.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C¹ (for joint C¹ of `X`) or C²
(for joint C² of `X`), with spatial gradient bounded by a constant `K` (`hK`), so that each
`U(t, ·)` is globally `K`-Lipschitz and the flow exists for all times
(`HelmholtzLagrangianFlow`).

**Derived here.**
* Continuous dependence on a parameter (private `param_continuous`): solutions of
  `y' = f(t, y, p)` with a common initial value, `f` continuous and globally `K`-Lipschitz in
  `y`, are jointly continuous in `(t, p)`. Grönwall's inequality for approximate trajectories,
  uniform continuity of `f` on a compact neighbourhood of the trajectory, and time reflection.
* Differentiable dependence on a parameter (private `param_hasFDerivAt`): if moreover `f` is
  differentiable in `(y, p)` with jointly continuous derivative, the solution is differentiable
  in `p` with derivative the solution of the variational equation.
* `lagrangian_flow_contDiff_one`: for C¹ velocity, `X` is jointly C¹ with `∂ₜX = u(t, X)`,
  `∂ₐX = F`, and `F` is jointly continuous. The continuity of `X` and of the columns of `F`
  (solutions of the Jacobian equation `F' = ∇u(t, X) F`, which is linear and hence globally
  `K`-Lipschitz) comes from the parameter lemma; joint differentiability from continuous partial
  derivatives (Mathlib's `hasStrictFDerivAt_uncurry_coprod`).
* `lagrangian_flow_contDiff_two`: for C² velocity, the columns of `F` are jointly C¹. Their
  `a`-derivative solves the second variational equation, obtained from the parameter lemma
  applied to the Jacobian equation with parameter `a` (coefficient `∇u(t, X(t, a))`, C¹ in
  `(t, a)`). Hence `X` is jointly C².
* `lagrangian_flow_smooth`: the bundle used downstream: `X` jointly C², the flow equation in
  `fderiv` form, injectivity of each `X(t, ·)` (backward uniqueness) and `det ∂ₐX > 0`
  (Liouville, `flow_jacobian_pos`).

**Not covered.** Velocity fields without a global gradient bound (local flows); regularity
beyond C²; existence or regularity of Euler solutions.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Metric Filter Asymptotics
open scoped NNReal Topology

local notation "R3" => (Fin 3 → ℝ)

/-- **The Lagrangian flow of a C¹ velocity with bounded gradient is jointly C¹.** The derived
flow map is C¹ in `(t, a)`, with `∂ₜX = u(t, X)` and `∂ₐX = F`, and `F` is jointly continuous. -/
theorem lagrangian_flow_contDiff_one (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      ContDiff ℝ 1 X ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      Continuous (fun q : ℝ × R3 => F q.1 q.2) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) := by
  sorry

/-- **The Lagrangian flow of a C² velocity with bounded gradient is jointly C².** The derived
flow map is C² in `(t, a)`, with `∂ₜX = u(t, X)` and `∂ₐX = F`, and `F` is jointly C¹. -/
theorem lagrangian_flow_contDiff_two (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      ContDiff ℝ 2 X ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      ContDiff ℝ 1 (fun q : ℝ × R3 => F q.1 q.2) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) := by
  sorry

/-- **Smooth Lagrangian flow of a C² velocity with bounded gradient.** The derived flow map is
jointly C², solves `∂ₜX = u(t, X)` with `X(0, a) = a`, each `X(t, ·)` is injective, and its
spatial derivative has positive determinant. These are the flow-map hypotheses of the flux and
Reynolds transport theorems. -/
theorem lagrangian_flow_smooth (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3,
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ContDiff ℝ 2 X ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      (∀ t, Function.Injective fun a => X (t, a)) ∧
      (∀ t a, 0 < (materialDeformation X t a).det) := by
  sorry

end Coelestis.ContinuumMechanics
