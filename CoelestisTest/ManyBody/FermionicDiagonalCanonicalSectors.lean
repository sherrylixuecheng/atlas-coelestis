import Coelestis.ManyBody.FermionicDiagonalCanonicalSectors

/-! MB-19 checks. Two witnesses of the diagonal CAR. The interior one has
both modes in the fiber `p = 3/5` with anomalous block
`V = (4/5)·[[0, 1], [−1, 0]]`, so `p² + 16/25 = 1` and `V` is skew; the
theorem then supplies the paired basis with block size `√(1 − 9/25)`. The
zero-fiber one is `p = 0`, `V = 1` on one mode, where the theorem returns
the unitary block `Bᴴ B = 1`. -/

set_option autoImplicit false
open Matrix
open scoped Matrix
namespace Coelestis.ManyBody.FermionicDiagonalCanonicalSectorsTest

noncomputable def pInterior : Fin 2 → ℝ := fun _ => 3 / 5

noncomputable def VInterior : Matrix (Fin 2) (Fin 2) ℂ := !![0, 4 / 5; -(4 / 5), 0]

theorem interior_nonneg : ∀ i, 0 ≤ pInterior i := fun _ => by norm_num [pInterior]

theorem interior_normal :
    Matrix.diagonal (fun i => (pInterior i : ℂ)) *
      Matrix.diagonal (fun i => (pInterior i : ℂ)) + VInterior * VInteriorᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pInterior, VInterior, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.vecMul, vec2_dotProduct,
      Matrix.vecHead, Matrix.vecTail, map_div₀, map_neg, map_ofNat]

theorem interior_pair :
    Matrix.diagonal (fun i => (pInterior i : ℂ)) * VInteriorᵀ +
      VInterior * Matrix.diagonal (fun i => (pInterior i : ℂ)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pInterior, VInterior, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.transpose_apply]

/-- Interior-fiber witness: the hypotheses hold together with `0 < p < 1`,
and the theorem produces the canonical skew-pair basis on the `3/5` fiber. -/
example := ((fermionic_diagonal_canonical_sectors pInterior VInterior interior_nonneg
  interior_normal interior_pair).2.2 (3 / 5)).2.2 (by norm_num) (by norm_num)

/-- Known answer: the interior block size is `√(1 − (3/5)²) = 4/5`, the
modulus of the entries of `VInterior`. -/
example : ((Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) : ℝ) : ℂ) = VInterior 0 1 := by
  rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : 0 ≤ (4 / 5 : ℝ))]
  norm_num [VInterior]

/-- Zero-fiber witness: `p = 0`, `V = 1` meets both CAR, and the theorem
returns a unitary anomalous block on the zero fiber. -/
example := ((fermionic_diagonal_canonical_sectors (fun _ : Fin 1 => (0 : ℝ))
  (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => le_rfl) (by simp) (by simp)).2.2 0).1 rfl

end Coelestis.ManyBody.FermionicDiagonalCanonicalSectorsTest
