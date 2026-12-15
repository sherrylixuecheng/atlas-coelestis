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

/-- Expand the cyclic dipole trace in the three norms and mutual dot products. -/
private theorem atm_trace_expand (u v w : Fin 3 → ℝ) :
    Matrix.trace (atmDipoleTensor u * atmDipoleTensor v * atmDipoleTensor w) =
      3 - 3 * (u ⬝ᵥ u + v ⬝ᵥ v + w ⬝ᵥ w) +
        9 * ((u ⬝ᵥ v)^2 + (v ⬝ᵥ w)^2 + (w ⬝ᵥ u)^2) -
        27 * (u ⬝ᵥ v) * (v ⬝ᵥ w) * (w ⬝ᵥ u) := by
  simp only [atmDipoleTensor, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul,
    dotProduct_comm u w]
  have htrace : Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℝ) = 3 := by simp
  rw [htrace]
  ring

/-- The oriented edges close, so the three normalized directions have singular Gram matrix. -/
private theorem atm_gram_relation {r s t : ℝ} (u v w : Fin 3 → ℝ) (hr : 0 < r)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hclose : r • u + s • v + t • w = 0) :
    (u ⬝ᵥ v)^2 + (v ⬝ᵥ w)^2 + (w ⬝ᵥ u)^2 =
      1 + 2 * (u ⬝ᵥ v) * (v ⬝ᵥ w) * (w ⬝ᵥ u) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![u, v, w] j) i
  have hker : M *ᵥ ![r, s, t] = 0 := by
    ext i
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using congrFun hclose i
  have hM : M.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker
      (i := 0) (mem_nonZeroDivisors_iff_ne_zero.mpr hr.ne')
  have hGram : Mᵀ * M = !![1, u ⬝ᵥ v, w ⬝ᵥ u;
                              u ⬝ᵥ v, 1, v ⬝ᵥ w;
                              w ⬝ᵥ u, v ⬝ᵥ w, 1] := by
    ext i j
    change (![u, v, w] i) ⬝ᵥ (![u, v, w] j) = _
    fin_cases i <;> fin_cases j <;>
      simp [hu, hv, hw, dotProduct_comm v u, dotProduct_comm w v, dotProduct_comm u w]
  have hdet : (Mᵀ * M).det = 0 := by rw [Matrix.det_mul, hM, mul_zero]
  rw [hGram, Matrix.det_fin_three] at hdet
  simp at hdet
  linear_combination -hdet

/-- The cyclic contraction reduces to the Axilrod–Teller–Muto angular and distance factor. -/
theorem atm_cyclicEnergy_eq (C9 : ℝ) {r s t : ℝ} (u v w : Fin 3 → ℝ)
    (hr : 0 < r) (_hs : 0 < s) (_ht : 0 < t)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hclose : r • u + s • v + t • w = 0) :
    atmCyclicEnergy C9 r s t u v w =
      C9 * (1 + 3 * (-(u ⬝ᵥ v)) * (-(v ⬝ᵥ w)) * (-(w ⬝ᵥ u))) / (r * s * t) ^ 3 := by
  unfold atmCyclicEnergy
  rw [atm_trace_expand, hu, hv, hw, atm_gram_relation u v w hr hu hv hw hclose]
  ring

end Coelestis.Intermolecular
