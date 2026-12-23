import CoelestisStatements.ContinuumMechanics.ReynoldsFlowMap
import CoelestisStatements.ContinuumMechanics.VortexLinePushforward
import Mathlib.Analysis.ODE.ExistUnique

/-!
# FL-07 · Vorticity pushforward and material vortex lines

Along the same smooth material flow, vorticity and the pushforward of
initial vorticity solve the same linear stretching equation. The spatial
velocity derivative is bounded on each compact time interval along a
trajectory, allowing linear ODE uniqueness. This derives the Cauchy
pushforward and transports initially parametrized vortex lines. For
incompressible velocity the same deformation has unit determinant.
Existence of the smooth flow and the Eulerian stretching law are inputs.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The deformation starts at the identity when the initial material map
identifies labels with their spatial positions. -/
theorem material_deformation_initial (X : ℝ × E → E) (hX : ContDiff ℝ 2 X)
    (hzero : ∀ a, X (0, a) = a) (a : E) :
    materialDeformation X 0 a = ContinuousLinearMap.id ℝ E := by
  sorry

/-- The material stretching equation derives the vorticity Cauchy formula
by comparison with the variational equation of the very same flow. -/
theorem helmholtz_vorticity_cauchy_of_flow
    (X V ω : ℝ × E → E)
    (hX : ContDiff ℝ 2 X) (hV : ContDiff ℝ 1 V)
    (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ s a, fderiv ℝ X (s, a) (1, 0) = V (s, X (s, a)))
    (hω : ∀ s a, HasDerivAt (fun u => ω (u, X (u, a)))
      (materialDeformation V s (X (s, a)) (ω (s, X (s, a)))) s)
    (t : ℝ) (a : E) :
    materialDeformation X t a (ω (0, a)) = ω (t, X (t, a)) := by
  sorry

/-- Integral curves of the initial vorticity are carried to vortex lines. -/
theorem helmholtz_vortex_line_of_flow
    (X V ω : ℝ × E → E)
    (hX : ContDiff ℝ 2 X) (hV : ContDiff ℝ 1 V)
    (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ s a, fderiv ℝ X (s, a) (1, 0) = V (s, X (s, a)))
    (hω : ∀ s a, HasDerivAt (fun u => ω (u, X (u, a)))
      (materialDeformation V s (X (s, a)) (ω (s, X (s, a)))) s)
    (γ : ℝ → E) (ρ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (ρ s • ω (0, γ s)) s) (t s : ℝ) :
    HasDerivAt (fun y => X (t, γ y)) (ρ s • ω (t, X (t, γ s))) s := by
  sorry

/-- The material deformation is volume preserving for an incompressible flow. -/
theorem helmholtz_material_volume_preservation
    {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 2 X) (hv : ∀ t, Differentiable ℝ (v t))
    (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (hDiv : ∀ t x, materialFlowDivergence b v t x = 0) (t : ℝ) (a : E) :
    (materialDeformation X t a).det = 1 := by
  sorry

end Coelestis.ContinuumMechanics
