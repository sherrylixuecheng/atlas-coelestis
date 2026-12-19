import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# EA-14 · Spherical Eshelby inclusion with dilatational eigenstrain

In the radial reduction of the three-dimensional, homogeneous isotropic
elastic transmission problem, write the interior displacement as `A r` and
the decaying exterior displacement as `A R³/r²` for sphere radius `R > 0`.
The radial and tangential strains are `u'` and `u/r`. The isotropic bulk and
shear moduli are `K, G > 0`, and the inclusion has dilatational eigenstrain
`e⋆ I`. The constructed solution satisfies radial equilibrium on both sides
and matches displacement and normal traction at the interface. Its interior
strain is uniform with coefficient `A = 3K e⋆/(3K + 4G)`.
The general ellipsoid, shear eigenstrains, the full weak transmission problem
and uniqueness beyond the displayed radial solution are outside scope.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- Common radial and tangential strain in the spherical inclusion. -/
noncomputable def eshelbyDilatationFactor (K G e : ℝ) : ℝ := 3 * K * e / (3 * K + 4 * G)

/-- Radial stress from the radial displacement and an isotropic eigenstrain. -/
noncomputable def eshelbyRadialStress (K G e : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  K * (deriv u r + 2 * (u r / r) - 3 * e) + 4 * G / 3 * (deriv u r - u r / r)

/-- Tangential stress from the radial displacement and an isotropic eigenstrain. -/
noncomputable def eshelbyTangentialStress (K G e : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  K * (deriv u r + 2 * (u r / r) - 3 * e) - 2 * G / 3 * (deriv u r - u r / r)

/-- The explicit spherical dilatation solves the radial transmission equations. -/
theorem eshelby_spherical_dilatation (K G e R : ℝ) (hK : 0 < K) (hG : 0 < G)
    (hR : 0 < R) :
    let A := eshelbyDilatationFactor K G e
    let uIn := fun r : ℝ => A * r
    let uOut := fun r : ℝ => A * R ^ 3 / r ^ 2
    let rrIn := eshelbyRadialStress K G e uIn
    let ttIn := eshelbyTangentialStress K G e uIn
    let rrOut := eshelbyRadialStress K G 0 uOut
    let ttOut := eshelbyTangentialStress K G 0 uOut
    uIn R = uOut R ∧ rrIn R = rrOut R ∧
      (∀ r, 0 < r → r < R → deriv uIn r = A ∧ uIn r / r = A ∧
        deriv rrIn r + 2 / r * (rrIn r - ttIn r) = 0) ∧
      (∀ r, R < r → deriv rrOut r + 2 / r * (rrOut r - ttOut r) = 0) := by
  sorry

end Coelestis.Elasticity
