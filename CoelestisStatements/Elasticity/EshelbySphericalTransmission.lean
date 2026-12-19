import CoelestisStatements.Elasticity.EshelbySphericalShearModes
import CoelestisStatements.Elasticity.EshelbyShearCartesianGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# EA-14 · Cartesian interface matching for the trace-free spherical inclusion

Use the interior affine displacement and the exterior pair of inverse
radial multipoles for a symmetric trace-free eigenstrain. At each point
of the unit sphere, take Cartesian derivatives of the exterior field and
contract its isotropic stress with the outward normal. This gives the same
traction as the interior stress after subtracting the eigenstrain. The
result checks the actual fields for the explicit Lamé-dependent
coefficients. Weak transmission, full equilibrium of the patched field,
and nonspherical inclusions remain separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.Elasticity

/-- First and second radial multipoles expressed in squared-radius coordinates. -/
noncomputable def eshelbyShearSquaredProfile (a b p q s : ℝ) : ℝ :=
  a * s ^ (-p / 2) + b * s ^ (-q / 2)

/-- The explicit shear multipoles match both displacement and physical traction
at every point of the unit sphere. The right-hand traction is the stress
of the interior affine field with the prescribed eigenstrain subtracted. -/
theorem eshelby_spherical_shear_cartesian_transmission
    (lam μ : ℝ) (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ)
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i)
    (hTrace : ∑ j, E j j = 0)
    (x : Fin 3 → ℝ) (hRadius : eshelbyShearRadiusSq x = 1) (i : Fin 3) :
    let A := 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ))
    let a := 2 * μ / (3 * (lam + 2 * μ))
    let b := (lam + μ) / (lam + 2 * μ)
    let F := eshelbyShearSquaredProfile a (2 * b / 5) 3 5
    let G := eshelbyShearSquaredProfile b (-b) 5 7
    let D := fun j k => deriv (fun t =>
      eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x k t) j) 0
    eshelbyShearDisplacement E F G x i = A * eshelbyShearLinear E x i ∧
      μ * (∑ j, (D i j + D j i) * x j) + lam * (∑ j, D j j) * x i =
        2 * μ * (A - 1) * eshelbyShearLinear E x i := by
  sorry

end Coelestis.Elasticity
