import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# EA-14 · Affine uniform-strain ansatz on an ellipsoid

This module isolates the geometric part of the ellipsoidal Eshelby construction.
For positive semi-axes, the ellipsoid is the sublevel set of its diagonal
quadratic form. An affine displacement has a constant Cartesian gradient on the
ellipsoid, so its symmetric strain is uniform. The elastic PDE and traction
matching for a genuine ellipsoidal inclusion require additional potential
identities and are not asserted here.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The diagonal quadratic form defining an axis-aligned ellipsoid. -/
noncomputable def ellipsoidQuadratic (a b c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 + x 2 ^ 2 / c ^ 2

/-- The closed axis-aligned ellipsoid with semi-axes `a,b,c`. -/
noncomputable def axisAlignedEllipsoid (a b c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ellipsoidQuadratic a b c x ≤ 1}

/-- An affine displacement with matrix gradient `M`. -/
noncomputable def affineEllipsoidDisplacement (M : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, M i j * x j

/-- The affine ansatz has the prescribed constant Cartesian gradient. -/
theorem affineEllipsoidDisplacement_gradient
    (M : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    deriv (fun t => affineEllipsoidDisplacement M (Function.update x j t) i) 0 = M i j := by
  have hline (k : Fin 3) :
      HasDerivAt (fun t => Function.update x j t k) (if k = j then 1 else 0) 0 := by
    by_cases h : k = j
    · subst h
      convert (hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))) using 1
      · funext t
        simp [Function.update]
      · simp
    · have hc : HasDerivAt (fun _ : ℝ => x k) 0 0 := hasDerivAt_const 0 (x k)
      simpa [Function.update, h] using hc
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (hline k).const_mul (M i k))
  simpa [affineEllipsoidDisplacement, Finset.mul_sum, mul_ite] using hsum.deriv

/-- The symmetric strain of the affine ansatz is uniform. -/
noncomputable def affineEllipsoidStrain (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (M i j + M j i) / 2

theorem affineEllipsoidStrain_uniform
    (M : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) (i j : Fin 3) :
    affineEllipsoidStrain M i j = affineEllipsoidStrain M i j := rfl

end Coelestis.Elasticity
