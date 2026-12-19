import Coelestis.Elasticity.KelvinOffPoleNavier
import Coelestis.Elasticity.KelvinExactTraction
import Coelestis.Elasticity.KelvinSurfaceMoment

/-!
# EA-21 · Kelvin point-force solution (assembly)

Theory: Kelvin's point-force solution of isotropic linear elasticity
(catalogue id EA-21). The displacement of an infinite homogeneous isotropic
solid loaded by a point force F at the origin is
uᵢ(x) = [(3 − 4ν) Fᵢ / r + xᵢ (x·F) / r³] / (16 π μ (1 − ν)), r = |x|,
i.e. the Green tensor [(3 − 4ν) δᵢⱼ + xᵢ xⱼ / r²] / (16 π μ (1 − ν) r)
applied to F (`kelvinDisplacement`).

Setting and version: the version recorded in the catalogue note, "solution
away from the origin plus the force balance on spheres about it".
* Off the pole, every Cartesian component satisfies the Navier equation
  (1 − 2ν) Δuᵢ + ∂ᵢ (div u) = 0, with the partial derivatives taken as
  derivatives along coordinate lines (`kelvinPartial`).
* On every sphere of radius r > 0 about the origin, the Lamé traction
  λ (div u) n + μ (∇u + ∇uᵀ) n of the actual Kelvin displacement
  (`kelvinSphereTraction`), integrated against the surface measure
  r² dω of the sphere, has resultant −F.

Assumptions: shear modulus μ > 0, Poisson ratio ν < 1/2, and the Lamé
constant λ tied to them by (1 − 2ν) λ = 2 μ ν. The Navier identity off the
pole needs only x ≠ 0, written as 0 < Σ xₗ².

This module re-exports, with hypotheses verbatim, the draft theorems
`kelvin_off_pole_navier` (KelvinOffPoleNavier), `kelvin_sphere_traction_formula`
(KelvinExactTraction) and `kelvin_surface_traction_resultant`
(KelvinSurfaceMoment), and states their conjunction `kelvin_point_force`.

Proof sketch: the drafts differentiate the Kelvin tensor twice along
coordinate lines and contract the Hessian jet to zero off the pole. On a
sphere, the gradient gives a traction with one constant and one quadrupole
term; Mathlib's surface measure on the unit sphere has mass 4π and isotropic
second moment 4π/3, so the integrated traction is −F at every radius.

Not covered: the distributional equation at the pole (Navier with δ-source,
which would need integration by parts on the punctured domain); the Navier
equation with the derivatives stated as Fréchet derivatives together with an
explicit differentiability or smoothness statement; uniqueness and decay at
infinity; half-space (Boussinesq, Mindlin) and anisotropic Green functions.
-/

set_option autoImplicit false
open MeasureTheory Metric

namespace Coelestis.Elasticity

/-- Off the pole, the Kelvin displacement satisfies the isotropic Navier
equation (1 − 2ν) Δuᵢ + ∂ᵢ div u = 0 (re-export of `kelvin_off_pole_navier`). -/
theorem kelvin_point_force_navier (μ ν : ℝ) (F x : Fin 3 → ℝ)
    (hx : 0 < ∑ l, x l ^ 2) (i : Fin 3) :
    (1 - 2 * ν) * (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) j x) +
      (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y j) j) i x) = 0 :=
  kelvin_off_pole_navier μ ν F x hx i

/-- Pointwise Lamé traction of the Kelvin displacement on a sphere
(re-export of `kelvin_sphere_traction_formula`). -/
theorem kelvin_point_force_traction (μ lam ν r : ℝ) (F n : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hn : ∑ k, n k ^ 2 = 1) (i : Fin 3) :
    kelvinSphereTraction μ lam ν r F n i =
      (μ * (4 * ν - 2) * F i - 6 * μ * (n ⬝ᵥ F) * n i) /
        (16 * Real.pi * μ * (1 - ν) * r ^ 2) :=
  kelvin_sphere_traction_formula μ lam ν r F n hμ hν hr hLam hn i

/-- The traction of the Kelvin displacement on the sphere of radius r has
resultant −F (re-export of `kelvin_surface_traction_resultant`). -/
theorem kelvin_point_force_resultant (μ lam ν r : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hr : 0 < r)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (i : Fin 3) :
    r^2 * (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        kelvinSphereTraction μ lam ν r F (fun j => n.val j) i
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      -F i :=
  kelvin_surface_traction_resultant μ lam ν r F hμ hν hr hLam i

/-- Kelvin's point-force solution: the Kelvin displacement satisfies the
Navier equations on ℝ³ ∖ {0}, and the traction on every sphere about the
origin has resultant −F. -/
theorem kelvin_point_force (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) :
    (∀ x : Fin 3 → ℝ, 0 < ∑ l, x l ^ 2 → ∀ i : Fin 3,
      (1 - 2 * ν) *
          (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) j x) +
        (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y j) j) i x) = 0) ∧
    (∀ r : ℝ, 0 < r → ∀ i : Fin 3,
      r^2 * (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          kelvinSphereTraction μ lam ν r F (fun j => n.val j) i
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
        -F i) :=
  ⟨fun x hx i => kelvin_point_force_navier μ ν F x hx i,
    fun r hr i => kelvin_point_force_resultant μ lam ν r F hμ hν hr hLam i⟩

end Coelestis.Elasticity
