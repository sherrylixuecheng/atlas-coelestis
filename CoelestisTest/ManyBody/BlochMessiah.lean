import Coelestis.ManyBody.BlochMessiah

/-! MB-20 checks. The pairing block with amplitudes 3/5 and 4/5 gives a nonzero
CAR-preserving example with an invertible normal block; it is fed to the two-mode
Bloch–Messiah theorem. Known answer: the pairing block has `-z` in its lower-left entry. -/

set_option autoImplicit false

namespace Coelestis.ManyBody

open Matrix

private noncomputable def normalBlock : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 0; 0, 3/5]
private noncomputable def inverseBlock : Matrix (Fin 2) (Fin 2) ℂ := !![5/3, 0; 0, 5/3]

private theorem car_witness : ∃ U V W : Matrix (Fin 2) (Fin 2) ℂ,
    W * U = 1 ∧ U * W = 1 ∧ U * Uᴴ + V * Vᴴ = 1 ∧
      U * Vᵀ + V * Uᵀ = 0 ∧ V 0 1 ≠ 0 := by
  have hNormal : normalBlockᵀ = normalBlock := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hPair : (fermionPairBlock (4/5))ᵀ = fermionPairBlock (-(4/5)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [transpose_apply, fermionPairBlock, of_apply]
  refine ⟨normalBlock, fermionPairBlock (4/5), inverseBlock, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [hNormal, hPair]
  all_goals
    first
    | ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [normalBlock, inverseBlock, fermionPairBlock, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, Complex.star_def, map_ofNat]
    | norm_num [fermionPairBlock]

example : fermionPairBlock (4/5) 1 0 = -(4/5 : ℂ) := rfl

/-- The theorem applied to the witness: a nonzero pairing block admits the canonical form. -/
example : ∃ (V C : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ) (q : ℂ),
    V 0 1 ≠ 0 ∧ C * Cᴴ = 1 ∧ 0 < p ∧ p ^ 2 + Complex.normSq q = 1 ∧
      V = C * fermionPairBlock q := by
  obtain ⟨U, V, W, hWU, hUW, hNormal, hPair, hV⟩ := car_witness
  obtain ⟨C, p, q, hC, hp, hpq, -, hVC⟩ :=
    blochMessiah_twoMode_of_inverse U V W hWU hUW hNormal hPair
  exact ⟨V, C, p, q, hV, hC, hp, hpq, hVC⟩

end Coelestis.ManyBody
