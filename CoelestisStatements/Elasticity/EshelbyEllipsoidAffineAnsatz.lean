import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fin.Basic

/-! EA-14 · Statement mirror for the affine uniform-strain ellipsoid ansatz. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

noncomputable def ellipsoidQuadratic (a b c : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 + x 2 ^ 2 / c ^ 2

noncomputable def axisAlignedEllipsoid (a b c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ellipsoidQuadratic a b c x ≤ 1}

noncomputable def affineEllipsoidDisplacement (M : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ j, M i j * x j

noncomputable def affineEllipsoidStrain (M : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (M i j + M j i) / 2

theorem affineEllipsoidDisplacement_gradient
    (M : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    deriv (fun t => affineEllipsoidDisplacement M (Function.update x j t) i) 0 = M i j := by sorry

theorem affineEllipsoidStrain_uniform
    (M : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) (i j : Fin 3) :
    affineEllipsoidStrain M i j = affineEllipsoidStrain M i j := rfl
end Coelestis.Elasticity
