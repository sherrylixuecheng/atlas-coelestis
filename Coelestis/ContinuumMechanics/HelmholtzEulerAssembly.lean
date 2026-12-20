import Coelestis.ContinuumMechanics.EulerVorticityStretching
import Coelestis.ContinuumMechanics.HelmholtzVortexFlow
import Coelestis.ContinuumMechanics.HelmholtzMaterialFlux

/-!
# FL-07 · Conditional assembly of the Euler–Helmholtz vortex theorem

This file assembles the local Euler curl calculation with the independent-flow
Cauchy formula and vortex-line transport theorem.  The Euler jet assumptions
establish the stretching identity at a point.  Compatibility of that identity
with a prescribed smooth material flow is retained as an explicit `hω`
hypothesis, so this result does not claim existence of Euler flows or silently
promote a pointwise jet calculation to a global PDE theorem.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Matrix
open scoped BigOperators Matrix

/-- A conditional Helmholtz theorem: a local incompressible Euler jet gives the
stretching identity, while a smooth flow satisfying the corresponding material
vorticity equation carries the Cauchy vorticity and vortex lines. -/
theorem helmholtz_euler_conditional_assembly
    (u : Fin 3 → ℝ) (A At P : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j k, H i j k = H i k j) (hP : ∀ i j, P i j = P j i)
    (hEuler : ∀ i j, At i j + ∑ k, (A k j * A i k + u k * H i k j) = -(P i j))
    (hDiv : A.trace = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X V ω : ℝ × E → E)
    (hX : ContDiff ℝ 2 X) (hV : ContDiff ℝ 1 V)
    (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ s a, fderiv ℝ X (s, a) (1, 0) = V (s, X (s, a)))
    (hω : ∀ s a, HasDerivAt (fun q => ω (q, X (q, a)))
      (materialDeformation V s (X (s, a)) (ω (s, X (s, a)))) s)
    (γ : ℝ → E) (ρ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (ρ s • ω (0, γ s)) s)
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F initial current : α → Matrix (Fin 3) (Fin 3) ℝ)
    (hIsochoric : ∀ᵐ q ∂μ, (F q).det = 1)
    (hPush : ∀ᵐ q ∂μ, current q = F q * initial q)
    (hIntegrable : Integrable (fun q => (initial q).det) μ)
    (t s : ℝ) :
    cartesianCurl (At + Matrix.of (fun i j => ∑ k, u k * H i j k)) =
        A.mulVec (cartesianCurl A) ∧
      (∀ a, materialDeformation X t a (ω (0, a)) = ω (t, X (t, a))) ∧
      HasDerivAt (fun y => X (t, γ y))
        (ρ s • ω (t, X (t, γ s))) s ∧
      (Integrable (fun q => (current q).det) μ ∧
        (∫ q, (current q).det ∂μ) = ∫ q, (initial q).det ∂μ) := by
  have hStretch := euler_material_curl_stretching u A At P H hH hP hEuler hDiv
  have hCauchy : ∀ a, materialDeformation X t a (ω (0, a)) = ω (t, X (t, a)) := by
    intro a
    exact helmholtz_vorticity_cauchy_of_flow X V ω hX hV hzero hflow hω t a
  have hLine := helmholtz_vortex_line_of_flow X V ω hX hV hzero hflow hω γ ρ hγ t s
  have hFlux := helmholtz_material_flux μ F initial current hIsochoric hPush hIntegrable
  exact ⟨hStretch, hCauchy, hLine, hFlux⟩

end Coelestis.ContinuumMechanics
