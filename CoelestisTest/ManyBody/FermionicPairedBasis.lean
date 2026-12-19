import Coelestis.ManyBody.FermionicPairedBasis

/-! MB-19 · The two-mode block supplies a witness and has one canonical pair. -/
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace Matrix
namespace Coelestis.ManyBody

example :
    ∃ w : OrthonormalBasis (Fin 1 × Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)),
      fermionicSkewConj (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (w (0, 0)) =
        w (0, 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
  have hA : Aᴴ * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hskew : Aᵀ = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  obtain ⟨k, w, hk, hp⟩ := fermionic_antiunitary_paired_basis (fermionicSkewConj A)
    (fermionic_skew_conj_inner A hA) (fermionic_skew_conj_square A hA hskew)
  rw [finrank_euclideanSpace, Fintype.card_fin] at hk
  have hk' : k = 1 := by omega
  subst k
  exact ⟨w, (hp 0).1⟩

end Coelestis.ManyBody
