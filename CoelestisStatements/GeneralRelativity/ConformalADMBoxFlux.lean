import Mathlib

/-!
# GR-16 · Conformally Euclidean ADM integrand and superharmonic box flux

For a general Cartesian conformal factor u(x), with no radial restriction,
the metric u⁴δ has exact ADM boundary integrand −8u³∂ᵢu. Applying the
Cartesian divergence theorem to −∇u gives a nonnegative linearized mass flux
on every box for a superharmonic conformal factor. Along expanding cubes
this flux converges to the normalized integral of −Δu. Control of the
u³ factor at infinity, the scalar curvature formula in geometric
definitions, and general asymptotically flat metrics remain separate.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.GeneralRelativity

/-- Cartesian derivatives in coordinate directions. -/
noncomputable def conformalPartial (u : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- Ordinary Euclidean Laplacian of the conformal factor. -/
noncomputable def conformalLaplacian (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, conformalPartial (conformalPartial u i) i x

/-- Coordinate component of the conformally Euclidean metric in dimension three. -/
def conformalMetricComponent (u : (Fin 3 → ℝ) → ℝ) (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  if i = j then (u x)^4 else 0

/-- The actual first-order ADM flux vector for the nonspherical conformal metric. -/
theorem conformal_adm_integrand (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    (∑ j, conformalPartial (conformalMetricComponent u i j) j x) -
      ∑ j, conformalPartial (conformalMetricComponent u j j) i x =
        -8 * (u x)^3 * conformalPartial u i x := by
  sorry

/-- Signed flux of coordinate components through the faces of a Cartesian box. -/
noncomputable def conformalBoxFlux (F : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (b i) y)) -
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (a i) y)))

/-- The flux of the gradient equals the Laplacian integral without any radial assumption. -/
theorem conformal_box_gradient_flux (u : (Fin 3 → ℝ) → ℝ) (a b : Fin 3 → ℝ)
    (hab : a ≤ b) (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : IntegrableOn (conformalLaplacian u) (Icc a b)) :
    conformalBoxFlux (conformalPartial u) a b = ∫ x in Icc a b, conformalLaplacian u x := by
  sorry

/-- The linearized ADM flux on expanding Cartesian cubes tends to the total
superharmonic source mass, and this mass is nonnegative. -/
theorem conformal_linearized_mass_limit (u : (Fin 3 → ℝ) → ℝ)
    (hDiff : ∀ i, Differentiable ℝ (conformalPartial u i))
    (hInt : Integrable (conformalLaplacian u))
    (hSuperharmonic : ∀ x, conformalLaplacian u x ≤ 0) :
    0 ≤ -(∫ x, conformalLaplacian u x) / (2 * Real.pi) ∧
    Tendsto (fun n : ℕ =>
      -conformalBoxFlux (conformalPartial u) (fun _ => -(n : ℝ)) (fun _ => (n : ℝ)) /
        (2 * Real.pi)) atTop (𝓝 (-(∫ x, conformalLaplacian u x) / (2 * Real.pi))) := by
  sorry

end Coelestis.GeneralRelativity
