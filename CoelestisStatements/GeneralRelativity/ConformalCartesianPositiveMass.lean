import Mathlib
import CoelestisStatements.GeneralRelativity.ConformalADMBoxFlux

/-! Statement mirror for GR-58. This records the assumptions and conclusion
of the conformal Cartesian cube-flux result. -/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

open Filter Set MeasureTheory
open scoped Topology

theorem conformal_weighted_face_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w f : X → ℝ) (η : ℝ)
    (hf : Integrable f μ) (hwf : Integrable (fun x => w x * f x) μ)
    (hWeight : ∀ᵐ x ∂μ, |w x - 1| ≤ η) :
    |(∫ x, w x * f x ∂μ) - (∫ x, f x ∂μ)| ≤ η * ∫ x, |f x| ∂μ := by
  sorry

theorem conformal_weighted_flux_limit (exactFlux linearFlux η : ℕ → ℝ) (C mass : ℝ)
    (hWeight : Tendsto η atTop (𝓝 0))
    (hError : ∀ n, |exactFlux n - linearFlux n| ≤ η n * C)
    (hLinear : Tendsto linearFlux atTop (𝓝 mass)) :
    Tendsto exactFlux atTop (𝓝 mass) := by
  sorry

noncomputable def conformalCubeAdmMass (u : (Fin 3 → ℝ) → ℝ) (n : ℕ) : ℝ :=
  -conformalBoxFlux (fun i x => (u x) ^ 3 * conformalPartial u i x)
    (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) / (2 * Real.pi)

theorem conformal_cartesian_positive_mass (u : (Fin 3 → ℝ) → ℝ)
    (hu : Differentiable ℝ u)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : Integrable (conformalLaplacian u))
    (hSuper : ∀ x, conformalLaplacian u x ≤ 0)
    (A : ℝ) (hA : 0 ≤ A) (η : ℕ → ℝ) (hη : ∀ n, 0 ≤ η n)
    (hLimit : Tendsto η atTop (𝓝 0))
    (hFace : ∀ (n : ℕ) (i : Fin 3) (s : ℝ), |s| = (n : ℝ) →
      ∀ y : Fin 2 → ℝ,
        y ∈ Icc (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) →
        |(u (i.insertNth s y)) ^ 3 - 1| ≤ η n ∧
        |conformalPartial u i (i.insertNth s y)| ≤ A / (1 + (n : ℝ)) ^ 2) :
    0 ≤ -(∫ x, conformalLaplacian u x) / (2 * Real.pi) ∧
    Tendsto (conformalCubeAdmMass u) atTop
      (𝓝 (-(∫ x, conformalLaplacian u x) / (2 * Real.pi))) := by
  sorry

end Coelestis.GeneralRelativity
