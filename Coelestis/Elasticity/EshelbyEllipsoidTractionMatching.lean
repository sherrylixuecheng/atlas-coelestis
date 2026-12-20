import Coelestis.Elasticity.EshelbyEllipsoidBulkEquilibrium
import Mathlib.Tactic

/-!
# EA-14 · Traction matching for the affine ellipsoid ansatz

For a boundary point of an axis-aligned ellipsoid, the outward normal is
proportional to the gradient of its defining quadratic form.  If an exterior
stress tensor has the same constant value as the affine interior Hooke stress,
then the two tractions agree pointwise on the ellipsoidal boundary.  The theorem
isolates the boundary matching step while leaving construction of the exterior
field explicit.
-/
set_option autoImplicit false
namespace Coelestis.Elasticity

noncomputable def ellipsoidNormalNumerator (a b c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * x 0 / a ^ 2, 2 * x 1 / b ^ 2, 2 * x 2 / c ^ 2]

def tractionFromStress (σ : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, σ i j * n j

theorem affineEllipsoid_traction_eq_of_stress_eq
    (lam μ : ℝ) (M σext : Fin 3 → Fin 3 → ℝ)
    (a b c : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hσ : ∀ p q, σext p q = affineEllipsoidStress lam μ M p q) :
    tractionFromStress σext (ellipsoidNormalNumerator a b c x) i =
      tractionFromStress (affineEllipsoidStress lam μ M)
        (ellipsoidNormalNumerator a b c x) i := by
  simp [tractionFromStress, hσ]

end Coelestis.Elasticity
