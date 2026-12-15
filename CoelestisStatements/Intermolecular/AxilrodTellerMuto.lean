import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Axilrod–Teller–Muto triple-dipole energy (IM-11)

The nonretarded, long-range model takes the connected third-order energy of three
isotropic atoms in the dipole approximation in its cyclic tensor-contraction form.
In units with `4π ε₀ = 1`, the scalar response factor is supplied as `C9 / 3`
in the convention `T(u) = I - 3 u uᵀ`. Here `u, v, w` are the unit vectors on the oriented edges
`1 → 2 → 3 → 1` and `r, s, t` are their respective positive lengths. The interior
angle cosines at vertices 2, 3, 1 are `−u ⬝ᵥ v, −v ⬝ᵥ w, −w ⬝ᵥ u`.

The proof expands the trace and uses the vanishing Gram determinant of the three
closing edge directions to reduce the result to the product of those cosines.
The reduction of the microscopic third-order perturbation sum to the cyclic
contraction, the calculation of the scalar response coefficient, anisotropy,
higher multipoles, retardation and short-range damping are outside the model.
For the isotropic contraction and coefficient normalization, see Misquitta et al.
(2014), equations (5)–(7), doi:10.1103/PhysRevB.89.045140.
-/

open scoped Matrix

namespace Coelestis.Intermolecular

/-- Dimensionless pair dipole tensor with the electrostatic interaction sign. -/
noncomputable def atmDipoleTensor (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec u u

/-- Isotropic connected triple-dipole energy in cyclic tensor-contraction form. -/
noncomputable def atmCyclicEnergy (C9 r s t : ℝ) (u v w : Fin 3 → ℝ) : ℝ :=
  (C9 / 3) * Matrix.trace (atmDipoleTensor u * atmDipoleTensor v * atmDipoleTensor w) /
    (r * s * t) ^ 3

/-- The cyclic contraction reduces to the Axilrod–Teller–Muto angular and distance factor. -/
theorem atm_cyclicEnergy_eq (C9 : ℝ) {r s t : ℝ} (u v w : Fin 3 → ℝ)
    (hr : 0 < r) (_hs : 0 < s) (_ht : 0 < t)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hclose : r • u + s • v + t • w = 0) :
    atmCyclicEnergy C9 r s t u v w =
      C9 * (1 + 3 * (-(u ⬝ᵥ v)) * (-(v ⬝ᵥ w)) * (-(w ⬝ᵥ u))) / (r * s * t) ^ 3 := by
  sorry

end Coelestis.Intermolecular
