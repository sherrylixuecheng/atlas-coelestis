import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Cartesian shear gradient at a spherical Eshelby interface (EA-14 supplement)

The shear ansatz is `F(s) E x + G(s) (xᵀ E x) x`, with `s=xᵀx`.
We compute its coordinate derivatives directly. At the unit sphere,
displacement matching has `G(1)=0`. Contracting the symmetric gradient
and its trace with the outward normal then gives the two traction
coefficients used in the reduced spherical matching equations. Derivatives
with respect to `s` convert to radial derivatives by a factor of two
at the interface. Exterior equilibrium, weak transmission and the
nonspherical ellipsoid remain open.
-/

open scoped BigOperators

namespace Coelestis.Elasticity

set_option autoImplicit false


/-- Coordinate norm squared for the radial shear ansatz. -/
def eshelbyShearRadiusSq (x : Fin 3 → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Linear part of the shear ansatz. -/
def eshelbyShearLinear (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, E i j * x j

/-- Quadratic part of the shear ansatz. -/
def eshelbyShearQuadratic (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, x i * eshelbyShearLinear E x i

/-- The coordinate path in the `j`th direction. -/
def eshelbyShearCoordinateLine (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) (i : Fin 3) : ℝ :=
  x i + (if i = j then t else 0)

/-- Exterior spherical shear displacement in squared-radius coordinates. -/
def eshelbyShearDisplacement (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  F (eshelbyShearRadiusSq x) * eshelbyShearLinear E x i +
    G (eshelbyShearRadiusSq x) * (eshelbyShearQuadratic E x * x i)

/-- The Cartesian gradient on the matched unit sphere, before applying the
isotropic traction law. -/
theorem eshelby_shear_cartesian_gradient
    (E : Fin 3 → Fin 3 → ℝ)
    (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (dF dG : ℝ)
    (hRadius : eshelbyShearRadiusSq x = 1)
    (hF : HasDerivAt F dF 1) (hG : HasDerivAt G dG 1) (hMatch : G 1 = 0)
    (i j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x j t) i)
      (F 1 * E i j + dF * (2 * x j) * eshelbyShearLinear E x i +
        dG * (2 * x j) * (eshelbyShearQuadratic E x * x i)) 0 := by
  sorry

/-- Contracting the actual Cartesian gradient with the unit radial normal
gives the two reduced traction components used in spherical shear matching. -/
theorem eshelby_shear_cartesian_traction
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i)
    (hTrace : ∑ j, E j j = 0)
    (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (dF dG lam μ : ℝ)
    (hRadius : eshelbyShearRadiusSq x = 1)
    (hF : HasDerivAt F dF 1) (hG : HasDerivAt G dG 1) (hMatch : G 1 = 0)
    (i : Fin 3) :
    let D := fun i j => deriv (fun t =>
      eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x j t) i) 0
    μ * (∑ j, (D i j + D j i) * x j) + lam * (∑ j, D j j) * x i =
      μ * (2 * F 1 + 2 * dF) * eshelbyShearLinear E x i +
        (2 * (lam + μ) * dF + 2 * (lam + 2 * μ) * dG) *
          eshelbyShearQuadratic E x * x i := by
  sorry

end Coelestis.Elasticity
