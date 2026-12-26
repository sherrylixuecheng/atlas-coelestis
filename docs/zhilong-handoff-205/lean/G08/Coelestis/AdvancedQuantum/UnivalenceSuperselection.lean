import QFT.Wightman.Framework.Axioms

/-!
# QA-06 · Univalence selection rule for mixed field content

Setting: a Poincaré-covariant Wightman family whose field components may have different spin
parities. The central element acts by a diagonal matrix with entries `sign a`.

`wightman_eq_zero_of_univalence_ne_one`: a distribution whose components have total sign
`∏ sign (α i) ≠ 1` vanishes. The case where all signs coincide is the odd-point rule for half-integer
spin. No locality or spectrum condition is used.

Proof idea: apply covariance to the pair `(-1, 0)`, which acts trivially on spacetime.

Catalogue id QA-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open QFT Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition

private theorem sl2c_conj_neg_one : sl2c_conj (-1 : SL2C) = -1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2c_conj]

private theorem lorentzOfSL2C_neg_one : lorentzOfSL2C (-1) = 1 := by
  have h : (lorentzOfSL2C (-1)).map (algebraMap ℝ ℂ) =
      (lorentzOfSL2C 1).map (algebraMap ℝ ℂ) := by
    rw [lorentzOfSL2C_map, lorentzOfSL2C_map, sl2c_conj_neg_one, sl2c_conj_one,
      spinorPhi_neg_neg]
  rw [← lorentzOfSL2C_one]
  exact Matrix.map_injective (algebraMap ℝ ℂ).injective h

/-- **QA-06 · Univalence selection rule.** -/
theorem wightman_eq_zero_of_univalence_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (hCov : PoincareCovariant R W)
    (sign : ι → ℂ) (hParity : R.σ ((-1 : SL2C), (-1 : SL2C)) = Matrix.diagonal sign)
    (n : ℕ) (α : Fin n → ι) (hSign : ∏ i, sign (α i) ≠ 1) : W n α = 0 := by
  classical
  ext f
  have hFix : ∀ x : Fin n → Fin 4 → ℝ, f (fun i => poincareAct 0 (-1) (x i)) = f x := by
    intro x
    congr 1
    funext i
    rw [poincareAct, lorentzOfSL2C_neg_one, Matrix.one_mulVec, add_zero]
  have hEq := hCov n 0 (-1) f f hFix α
  have hRep : R.rep (-1) = Matrix.diagonal sign := by
    rw [HolomorphicLorentzRep.rep_apply, sl2c_conj_neg_one, hParity]
  rw [hRep, Finset.sum_eq_single α] at hEq
  · simp only [Matrix.diagonal_apply_eq] at hEq
    have hZero : (1 - ∏ i, sign (α i)) * W n α f = 0 := by linear_combination hEq
    rcases mul_eq_zero.1 hZero with h | h
    · exact absurd (sub_eq_zero.1 h).symm hSign
    · simpa using h
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (Matrix.diagonal_apply_ne sign fun h => hi h.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ α) h

end Coelestis.AdvancedQuantum
