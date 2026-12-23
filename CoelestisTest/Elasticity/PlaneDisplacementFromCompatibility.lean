import Coelestis.Elasticity.PlaneDisplacementFromCompatibility
import Mathlib.Tactic.NormNum

/-!
# Tests for `Elasticity.PlaneDisplacementFromCompatibility`

Non-vacuity: the uniform strain `ε_xx = 1, ε_yy = ε_xy = 0` on the whole plane (open and convex)
is `C²` and compatible, so all hypotheses of `plane_displacement_of_compatibility` hold together;
the same field satisfies the hypotheses and the left side of the whole-plane equivalence.
Known answer: the displacement `u = (x, 0)` has `ε_xx = ∂_x u_x = 1`, the strain the theorem
reconstructs (up to a rigid motion) from the uniform field above.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

open LeanSolid.Math LeanSolid.Plane.Airy LeanSolid.LinearElasticity Coelestis.Elasticity

/-- The compatibility residual of a constant strain field vanishes. -/
private theorem compatibility_const (a b c : ℝ) (x : LeanSolid.Math.Vector 2) :
    compatibility (fun _ => a) (fun _ => b) (fun _ => c) x = 0 := by
  simp [compatibility, partial_const]

/-- Witness: the hypotheses of the convex-domain theorem hold together for a uniform strain on
`Set.univ`, and the theorem yields a displacement. -/
example : ∃ u : LeanSolid.Math.Vector 2 → LeanSolid.Math.Vector 2,
    (∀ i, ContDiffOn ℝ 3 (fun x => u x i) Set.univ) ∧
    ∀ x ∈ (Set.univ : Set (LeanSolid.Math.Vector 2)),
      strainField u x 0 0 = 1 ∧ strainField u x 1 1 = 0 ∧ strainField u x 0 1 = 0 :=
  plane_displacement_of_compatibility convex_univ isOpen_univ (fun _ => 1) (fun _ => 0)
    (fun _ => 0) contDiffOn_const contDiffOn_const contDiffOn_const
    (fun x _ => compatibility_const 1 0 0 x)

/-- Witness: the whole-plane equivalence applies to the uniform strain. -/
example : ∃ u : LeanSolid.Math.Vector 2 → LeanSolid.Math.Vector 2,
    (∀ i, ContDiff ℝ 3 (fun x => u x i)) ∧
    ∀ x, strainField u x 0 0 = 1 ∧ strainField u x 1 1 = 0 ∧ strainField u x 0 1 = 0 :=
  (plane_compatible_iff_exists_displacement (fun _ => 1) (fun _ => 0) (fun _ => 0)
    contDiff_const contDiff_const contDiff_const).mp (fun x => compatibility_const 1 0 0 x)

/-- Known answer: the displacement `u = (x, 0)` has normal strain `ε_xx = 1`. -/
example (x : LeanSolid.Math.Vector 2) :
    strainField (fun y => (![y 0, 0] : LeanSolid.Math.Vector 2)) x 0 0 = 1 := by
  show (1 / 2 : ℝ) * (partialDeriv (fun y : LeanSolid.Math.Vector 2 => y 0) 0 x +
    partialDeriv (fun y : LeanSolid.Math.Vector 2 => y 0) 0 x) = 1
  rw [partial_coord]
  norm_num

end Coelestis.Elasticity.Test
