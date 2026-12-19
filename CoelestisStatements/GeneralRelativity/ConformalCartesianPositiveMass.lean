import Mathlib
import CoelestisStatements.GeneralRelativity.ConformalADMBoxFlux

/-!
# GR-16 · Removing the conformal boundary weight in the ADM mass limit

For each coordinate boundary, use a finite collection of signed outward
gradient densities, integrated against a shared face measure. Assume the
absolute flux sums stay bounded and the weight u³ converges uniformly to
one on these faces. The exact u³-weighted mass flux and its linearized
counterpart then have the same limit. This is the boundary-error step;
asymptotic estimates, the geometric curvature identity and nonconformal
metrics lie outside it.
-/

section

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Filter MeasureTheory
open scoped Topology
/-- Quantitative control of one weighted flux error by its absolute flux. -/
theorem conformal_weighted_face_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w f : X → ℝ) (η : ℝ)
    (hf : Integrable f μ) (hwf : Integrable (fun x => w x * f x) μ)
    (hWeight : ∀ᵐ x ∂μ, |w x - 1| ≤ η) :
    |(∫ x, w x * f x ∂μ) - (∫ x, f x ∂μ)| ≤ η * ∫ x, |f x| ∂μ := by
  sorry

/-- A uniform boundary error tending to zero transfers the ADM flux limit. -/
theorem conformal_weighted_flux_limit (exactFlux linearFlux η : ℕ → ℝ) (C mass : ℝ)
    (hWeight : Tendsto η atTop (𝓝 0))
    (hError : ∀ n, |exactFlux n - linearFlux n| ≤ η n * C)
    (hLinear : Tendsto linearFlux atTop (𝓝 mass)) :
    Tendsto exactFlux atTop (𝓝 mass) := by
  sorry

end Coelestis.GeneralRelativity

end

/-!
# GR-16 · Nonnegative exact ADM cube-flux limit for a conformal metric

For the Cartesian metric u⁴δ the exact ADM integrand is −8u³∂ᵢu.
Here u is differentiable, its partial derivatives are differentiable,
and its Euclidean Laplacian is integrable and nonpositive. Assume u³
tends uniformly to one on the expanding cube faces and the gradient
there is O((1+n)⁻²). The actual weighted cube flux converges to the
nonnegative integral of −Δu/(2π). The general positive mass theorem,
its rigidity, and conversion from geometric scalar curvature and from
spherical ADM fluxes are separate.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open Filter Set MeasureTheory
open scoped Topology

/-- Exact conformal ADM boundary integral on a cube of radius n. -/
noncomputable def conformalCubeAdmMass (u : (Fin 3 → ℝ) → ℝ) (n : ℕ) : ℝ :=
  -conformalBoxFlux (fun i x => (u x) ^ 3 * conformalPartial u i x)
    (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) / (2 * Real.pi)
/-- The exact conformal cube flux has a nonnegative limit under Cartesian decay. -/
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
    Tendsto (conformalCubeAdmMass u) atTop (𝓝 (-(∫ x, conformalLaplacian u x) / (2 * Real.pi))) := by
  sorry

end Coelestis.GeneralRelativity
