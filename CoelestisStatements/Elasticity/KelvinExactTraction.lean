import CoelestisStatements.Elasticity.KelvinKernelDerivative
import CoelestisStatements.Elasticity.KelvinOffPoleNavier

/-!
# EA-21 · Exact Kelvin traction on a sphere

Apply the directional derivative of the Kelvin displacement to each
Cartesian basis vector. The three contractions of this gradient determine
the Lamé traction on an enclosing sphere. Its averaged resultant is the
negative of the source force when the angular average has the spherical
second moment. This supplies the flux of the actual kernel at every radius.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Actual Lamé traction of the Kelvin displacement at r n, contracted
with the supplied unit normal n. -/
noncomputable def kelvinSphereTraction (μ lam ν r : ℝ) (F n : Fin 3 → ℝ)
    (i : Fin 3) : ℝ :=
  let D := fun i j => kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j
    (fun k => r * n k)
  lam * (∑ j, D j j) * n i +
    μ * ((∑ j, D i j * n j) + ∑ j, D j i * n j)

/-- The pointwise spherical traction has one constant and one quadrupole term. -/
theorem kelvin_sphere_traction_formula (μ lam ν r : ℝ) (F n : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hn : ∑ k, n k ^ 2 = 1) (i : Fin 3) :
    kelvinSphereTraction μ lam ν r F n i =
      (μ * (4 * ν - 2) * F i - 6 * μ * (n ⬝ᵥ F) * n i) /
        (16 * Real.pi * μ * (1 - ν) * r ^ 2) := by
  sorry

/-- An angular measure supported on unit normals has the Kelvin resultant
whenever its normalized second moment is isotropic. The linear functional
is stated on the sphere itself so no unit-normal condition is needed off it. -/
theorem kelvin_sphere_actual_resultant (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (average : ({n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1} → ℝ) →ₗ[ℝ] ℝ)
    (hAvgOne : average (fun _ => 1) = 1)
    (hAvgMoment : ∀ i, average (fun n => (n.val ⬝ᵥ F) * n.val i) = F i / 3)
    (i : Fin 3) :
    4 * Real.pi * r ^ 2 * average (fun n => kelvinSphereTraction μ lam ν r F n.val i) =
      -F i := by
  sorry

open Filter MeasureTheory Set
open scoped Topology

/-- A test-weighted angular flux converges to the source force applied
to the value of the test at the pole. The angular measure is normalized,
supported on unit normals, and has the isotropic second moment. The
bulk integration by parts on the punctured domain is a separate step. -/
theorem kelvin_sphere_weighted_pole (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (ω : Measure (Fin 3 → ℝ)) [IsLocallyFiniteMeasure ω]
    (hSupp : ∀ᵐ n ∂ω.restrict K, ∑ k, n k ^ 2 = 1)
    (hOne : (∫ n in K, (1 : ℝ) ∂ω) = 1)
    (hMom : ∀ i, (∫ n in K, (n ⬝ᵥ F) * n i ∂ω) = F i / 3)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    Tendsto (fun r : ℝ => ∫ n in K, 4 * Real.pi * r ^ 2 *
      kelvinSphereTraction μ lam ν r F n i * φ (fun j => r * n j) ∂ω)
      (𝓝[>] 0) (𝓝 (-F i * φ 0)) := by
  sorry

end Coelestis.Elasticity
