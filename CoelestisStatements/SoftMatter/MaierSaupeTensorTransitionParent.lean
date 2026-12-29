import CoelestisStatements.SoftMatter.MaierSaupeTensorParent

/-!
# PS-14 · First-order transition of the full spherical Maier–Saupe model

For a full equilibrium, the second-moment tensor is axial. In its director
the full squared-dot-product energy equals the scalar orientational energy
up to the normalization constant. The Frobenius residual gives the
global comparison against arbitrary finite-entropy orientation densities.
The uniform law of the polar cosine transfers the fixed-axis phase
diagram to the full tensor model at positive coupling.
-/

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- In the director picked by any full equilibrium, its free energy
reduces exactly to the fixed-axis scalar problem with inverse coupling
`3/(4α)`. Every scalar equilibrium for that director also minimizes
the full tensor free energy. -/
theorem maierSaupe_tensor_minimizer_fixed_axis (α : ℝ) (hα : 0 < α) (f : E → ℝ)
    (hf : IsMaierSaupeTensorMinimizer α f) :
    ∃ n : MaierSaupeSphere,
      let c := fun x : E => ⟪(n : E), x⟫_ℝ
      let b := 3 / (4 * α)
      IsMaierSaupeOrientationMinimizer maierSaupeTensorLaw c b f ∧
        maierSaupeTensorEnergy α f = maierSaupeOrientationEnergy maierSaupeTensorLaw c b f - α / 6 ∧
        ∀ g, IsMaierSaupeOrientationMinimizer maierSaupeTensorLaw c b g →
          IsMaierSaupeTensorMinimizer α g := by
  sorry

/-- The full spherical Maier–Saupe tensor model has a first-order
transition, with the same coexistence and order gap as its fixed-axis
scalar model under the inverse-coupling conversion `α = 3/(4b)`. -/
theorem maierSaupe_tensor_first_order_transition :
    ∃ b₀ δ : ℝ, 1 / 10 < b₀ ∧ 0 < δ ∧
      IsMaierSaupeTensorMinimizer (3 / (4 * b₀)) (fun _ => 1) ∧
      (∃ (f : E → ℝ) (n : MaierSaupeSphere),
        IsMaierSaupeTensorMinimizer (3 / (4 * b₀)) f ∧
        maierSaupeOrientationMoment maierSaupeTensorLaw (fun x : E => ⟪(n : E), x⟫_ℝ) f = δ) ∧
      (∀ b > b₀, IsMaierSaupeTensorMinimizer (3 / (4 * b)) (fun _ => 1) ∧
        ∀ f, IsMaierSaupeTensorMinimizer (3 / (4 * b)) f → f =ᵐ[maierSaupeTensorLaw] fun _ => 1) ∧
      (∀ b : ℝ, 0 < b → b < b₀ → ∀ f, IsMaierSaupeTensorMinimizer (3 / (4 * b)) f →
        ∃ n : MaierSaupeSphere, δ ≤
          maierSaupeOrientationMoment maierSaupeTensorLaw (fun x : E => ⟪(n : E), x⟫_ℝ) f) := by
  sorry

end Coelestis.SoftMatter
