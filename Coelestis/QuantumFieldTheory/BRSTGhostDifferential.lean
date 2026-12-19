import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Abel

/-!
# Low-degree BRST ghost differential (QF-134, supplement to QF-27)

For a gauge Lie algebra and a coefficient module carrying its infinitesimal
action, the Chevalley–Eilenberg differential describes the algebraic ghost sector.
We use its pointwise formulas in degrees zero, one and two. The two square-zero
compositions use the representation identity and the Jacobi identity,
respectively. The formulas apply to finite-dimensional gauge Lie algebras and
are stated over an arbitrary commutative ring.

This covers the algebraic ghost differential in input degrees zero and one.
The Faddeev–Popov determinant, the gauge-fixed action and gauge independence
of a functional integral are outside this model.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M]

/-- The degree-zero ghost differential is the infinitesimal action on a coefficient. -/
def brstGhostD0 [LieModule R L M] (m : M) : L →ₗ[R] M where
  toFun x := ⁅x, m⁆
  map_add' x y := add_lie x y m
  map_smul' r x := smul_lie r x m

/-- The degree-one ghost differential evaluated on two gauge generators. -/
def brstGhostD1 (f : L →ₗ[R] M) (x y : L) : M :=
  ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆

/-- The degree-two ghost differential evaluated on three gauge generators.
For an alternating bilinear cochain, this is the alternating degree-three formula. -/
def brstGhostD2 (f : L → L → M) (x y z : L) : M :=
  ⁅x, f y z⁆ + ⁅y, f z x⁆ + ⁅z, f x y⁆ -
    f ⁅x, y⁆ z - f ⁅y, z⁆ x - f ⁅z, x⁆ y

/-- The degree-one differential vanishes on repeated inputs. -/
theorem brstGhostD1_alternating (f : L →ₗ[R] M) (x : L) :
    brstGhostD1 f x x = 0 := by
  simp [brstGhostD1]

/-- The BRST ghost differential squares to zero on degree-zero cochains. -/
theorem brstGhostD1_D0 [LieModule R L M] (m : M) (x y : L) :
    brstGhostD1 (brstGhostD0 (R := R) m) x y = 0 := by
  simp [brstGhostD1, brstGhostD0, lie_lie]

/-- The BRST ghost differential squares to zero on degree-one cochains. -/
theorem brstGhostD2_D1 (f : L →ₗ[R] M) (x y z : L) :
    brstGhostD2 (brstGhostD1 f) x y z = 0 := by
  have hJacobi : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← neg_eq_zero, neg_add, neg_add, lie_skew, lie_skew, lie_skew]
    simpa [add_comm, add_left_comm, add_assoc] using lie_jacobi x y z
  have hJacobiCoeffs :
      f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← map_add, ← map_add, hJacobi, map_zero]
  simp only [brstGhostD2, brstGhostD1, lie_sub,
    lie_lie x y (f z), lie_lie y z (f x), lie_lie z x (f y)]
  calc
    _ = f ⁅⁅x, y⁆, z⁆ + f ⁅⁅y, z⁆, x⁆ + f ⁅⁅z, x⁆, y⁆ := by abel
    _ = 0 := hJacobiCoeffs

end Coelestis.QuantumFieldTheory
