import Coelestis.SolidState.CrystallographicPointGroups
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fintype.Perm

/-!
# SS-54 · Integral isometries of a primitive rhombohedral Gram form

In the three primitive coordinates the Gram diagonal is `A` and every
off-diagonal entry is `B`. Positive definiteness is exactly
`A - B > 0` and `A + 2B > 0`. Exclude the three special ratios
`B/A = -1/3, 0, 1/2`.

The minimum squared Gram norm in a coset modulo twice the lattice
depends on the number of odd coordinates. Away from the nonzero
exceptional ratios, the three weight-one cosets are exactly the cosets
of minimum value `A`. Their minimizing vectors are the signed primitive
axes. Preservation of the nonzero cross terms forces all signs to agree,
giving twelve matrices. No irrationality hypothesis is needed.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- The two-parameter symmetric Gram matrix in the primitive basis. -/
def primitiveRhombohedralGram {R : Type*} (A B : R) : Matrix (Fin 3) (Fin 3) R :=
  !![A, B, B; B, A, B; B, B, A]

/-- A coordinate permutation followed by an optional common sign change. -/
def rhombohedralSignedPermutation (p : Bool × Equiv.Perm (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = p.2 j then (if p.1 then -1 else 1) else 0

/-- Exact positive-definiteness range for the primitive rhombohedral Gram form. -/
theorem primitive_rhombohedral_gram_posDef (A B : ℝ) :
    (primitiveRhombohedralGram A B).PosDef ↔ 0 < A - B ∧ 0 < A + 2 * B := by
  constructor
  · intro h
    have hNe1 : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro hz
      have he := congrFun hz 0
      norm_num at he
    have hNe2 : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0 := by
      intro hz
      have he := congrFun hz 0
      norm_num at he
    have h1 := h.dotProduct_mulVec_pos hNe1
    have h2 := h.dotProduct_mulVec_pos hNe2
    norm_num [dotProduct, Matrix.mulVec, primitiveRhombohedralGram, Fin.sum_univ_three] at h1 h2
    constructor <;> linarith
  · rintro ⟨hU, hW⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · change (primitiveRhombohedralGram A B)ᴴ = primitiveRhombohedralGram A B
      ext i j
      fin_cases i <;> fin_cases j <;> simp [primitiveRhombohedralGram, Matrix.conjTranspose_apply]
    · intro v hv
      let Q := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      let S := v 0 + v 1 + v 2
      have hQ : 0 < Q := by
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
          by_contra! h
          exact hv (funext h)
        have hSum : 0 < ∑ i : Fin 3, v i ^ 2 :=
          Finset.sum_pos' (fun i _ => sq_nonneg (v i))
            ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
        simpa only [Fin.sum_univ_three, Q] using hSum
      have hExpr : star v ⬝ᵥ (primitiveRhombohedralGram A B *ᵥ v) =
          (A - B) * Q + B * S ^ 2 := by
        norm_num [dotProduct, Matrix.mulVec, primitiveRhombohedralGram, Fin.sum_univ_three, Q, S]
        ring
      rw [hExpr]
      by_cases hB : 0 ≤ B
      · exact add_pos_of_pos_of_nonneg (mul_pos hU hQ) (mul_nonneg hB (sq_nonneg _))
      · have hSq : S ^ 2 ≤ 3 * Q := by
          dsimp [S, Q]
          nlinarith only [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 1 - v 2)]
        have hm := mul_le_mul_of_nonpos_left hSq (le_of_not_ge hB)
        linarith [mul_pos hW hQ]

private abbrev RVector := Fin 3 → ℤ

private abbrev RMatrix := Matrix (Fin 3) (Fin 3) ℤ

private def rhoN (v : RVector) : ℤ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
private def rhoS (v : RVector) : ℤ := v 0 + v 1 + v 2
private def rhoD (v : RVector) : ℤ :=
  (v 0 - v 1) ^ 2 + (v 0 - v 2) ^ 2 + (v 1 - v 2) ^ 2
private def rhoOdd (v : RVector) : ℤ := v 0 % 2 + v 1 % 2 + v 2 % 2

private def rhoParity (v w : RVector) : Prop := ∀ i, v i % 2 = w i % 2

private def rhoQ (A B : ℝ) (v : RVector) : ℝ :=
  (A - B) * (rhoN v : ℝ) + B * (rhoS v : ℝ) ^ 2

private theorem rho_disparity (v : RVector) : rhoD v = 3 * rhoN v - rhoS v ^ 2 := by
  unfold rhoD rhoN rhoS
  ring

private theorem rho_q_disparity (A B : ℝ) (v : RVector) :
    rhoQ A B v = (A - B) / 3 * (rhoD v : ℝ) + (A + 2 * B) / 3 * (rhoS v : ℝ) ^ 2 := by
  rw [rhoD, rhoS, rhoQ, rhoN, rhoS]
  push_cast
  ring

private theorem rho_mod_two_values (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by omega

private theorem rho_int_sq_lower {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have := sq_pos_of_ne_zero hx
  omega

private theorem rho_int_sq_bound {x k : ℤ} (hk : 0 ≤ k) (h : x ≤ -k ∨ k ≤ x) :
    k ^ 2 ≤ x ^ 2 := by
  rcases h with h | h
  · simpa using pow_le_pow_left₀ hk (show k ≤ -x by omega) 2
  · exact pow_le_pow_left₀ hk h 2

private theorem rho_residue_le_sq (x : ℤ) : x % 2 ≤ x ^ 2 := by
  rcases rho_mod_two_values x with h | h
  · rw [h]
    exact sq_nonneg _
  · rw [h]
    exact rho_int_sq_lower (by omega)

private theorem rho_odd_le_norm (v : RVector) : rhoOdd v ≤ rhoN v :=
  add_le_add (add_le_add (rho_residue_le_sq _) (rho_residue_le_sq _)) (rho_residue_le_sq _)

private theorem rho_odd_bounds (v : RVector) : 0 ≤ rhoOdd v ∧ rhoOdd v ≤ 3 := by
  unfold rhoOdd
  omega

private theorem rho_sum_parity (v : RVector) : rhoS v % 2 = rhoOdd v % 2 := by
  unfold rhoS rhoOdd
  omega

private theorem rho_disparity_lower (v : RVector) (h : rhoOdd v = 1 ∨ rhoOdd v = 2) :
    2 ≤ rhoD v := by
  have hDiff (x y : ℤ) (hn : x % 2 ≠ y % 2) : 1 ≤ (x - y) ^ 2 :=
    rho_int_sq_lower (fun hz => hn (by rw [sub_eq_zero.mp hz]))
  have h01 := hDiff (v 0) (v 1)
  have h02 := hDiff (v 0) (v 2)
  have h12 := hDiff (v 1) (v 2)
  have h01z := sq_nonneg (v 0 - v 1)
  have h02z := sq_nonneg (v 0 - v 2)
  have h12z := sq_nonneg (v 1 - v 2)
  unfold rhoD rhoOdd at *
  omega

private theorem rho_odd_parity_representative (v : RVector) :
    ∃ z, rhoParity z v ∧ rhoN z = rhoOdd v ∧ rhoS z = rhoOdd v := by
  let z (i : Fin 3) := v i % 2
  have hSq (i : Fin 3) : z i ^ 2 = z i := by
    rcases rho_mod_two_values (v i) with h | h <;> norm_num [z, h]
  refine ⟨z, fun i => Int.emod_emod _ _, ?_, rfl⟩
  simp only [rhoN, hSq, z, rhoOdd]

private theorem rho_flipped_parity_representative (v : RVector) (hv : 0 < rhoOdd v) :
    ∃ z, rhoParity z v ∧ rhoN z = rhoOdd v ∧ rhoS z = rhoOdd v - 2 := by
  obtain ⟨i, hi⟩ : ∃ i, v i % 2 = 1 := by
    by_contra! h
    have a := h 0
    have b := h 1
    have c := h 2
    unfold rhoOdd at hv
    omega
  let z (j : Fin 3) := if j = i then -(v j % 2) else v j % 2
  have hSq (j : Fin 3) : z j ^ 2 = v j % 2 := by
    have hP : (v j % 2) ^ 2 = v j % 2 := by
      rcases rho_mod_two_values (v j) with h | h <;> norm_num [h]
    by_cases hj : j = i
    · subst j
      norm_num [z, hi]
    · simp [z, hj, hP]
  refine ⟨z, ?_, by simp only [rhoN, hSq, rhoOdd], ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      norm_num [z, hi]
    · simp [z, hj]
  · fin_cases i <;> simp [rhoS, rhoOdd, z] at * <;> omega

private noncomputable def rhoCosetMin (A B : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else if n = 1 then A else if n = 2 then
    (if 0 ≤ B then 2 * (A - B) else 2 * (A + B))
  else if 0 ≤ B then 3 * A - 2 * B else 3 * (A + 2 * B)

private theorem rho_odd_coset_lower (A B : ℝ) (hU : 0 < A - B) (hW : 0 < A + 2 * B)
    (v : RVector) : rhoCosetMin A B (rhoOdd v) ≤ rhoQ A B v := by
  have hQ := rho_odd_le_norm v
  have hP := rho_sum_parity v
  have hRange := rho_odd_bounds v
  have hCases : rhoOdd v = 0 ∨ rhoOdd v = 1 ∨ rhoOdd v = 2 ∨ rhoOdd v = 3 := by omega
  have h1 (hw : rhoOdd v = 1 ∨ rhoOdd v = 3) : (1 : ℝ) ≤ (rhoS v : ℝ) ^ 2 := by
    have hn : rhoS v ≠ 0 := by omega
    exact_mod_cast rho_int_sq_lower hn
  have h2 (hw : rhoOdd v = 2) (hn : rhoS v ≠ 0) : (4 : ℝ) ≤ (rhoS v : ℝ) ^ 2 := by
    have he : rhoS v ≤ -2 ∨ 2 ≤ rhoS v := by omega
    exact_mod_cast rho_int_sq_bound (by decide : (0 : ℤ) ≤ 2) he
  have hDiff (hw : rhoOdd v = 1 ∨ rhoOdd v = 2) : (2 : ℝ) ≤ rhoD v := by
    exact_mod_cast rho_disparity_lower v hw
  have hQr : (rhoOdd v : ℝ) ≤ rhoN v := by exact_mod_cast hQ
  by_cases hB : 0 ≤ B
  · rcases hCases with hz | hO | hT | hR
    · simpa only [rhoCosetMin, hz, ite_true, rho_q_disparity] using
        add_nonneg (mul_nonneg (by linarith : 0 ≤ (A - B) / 3)
          (by exact_mod_cast (show 0 ≤ rhoD v by unfold rhoD; positivity)))
          (mul_nonneg (by linarith : 0 ≤ (A + 2 * B) / 3) (sq_nonneg (rhoS v : ℝ)))
    · have hpq : (1 : ℝ) ≤ rhoN v := by simpa [hO] using hQr
      simp [rhoCosetMin, hO, rhoQ]
      nlinarith only [mul_le_mul_of_nonneg_left hpq hU.le,
        mul_le_mul_of_nonneg_left (h1 (.inl hO)) hB]
    · have hpq : (2 : ℝ) ≤ rhoN v := by simpa [hT] using hQr
      simp [rhoCosetMin, hT, rhoQ, hB]
      nlinarith only [mul_le_mul_of_nonneg_left hpq hU.le, mul_nonneg hB (sq_nonneg (rhoS v : ℝ))]
    · have hpq : (3 : ℝ) ≤ rhoN v := by simpa [hR] using hQr
      simp [rhoCosetMin, hR, rhoQ, hB]
      nlinarith only [mul_le_mul_of_nonneg_left hpq hU.le,
        mul_le_mul_of_nonneg_left (h1 (.inr hR)) hB]
  · have hU3 : 0 ≤ (A - B) / 3 := by positivity
    have hW3 : 0 ≤ (A + 2 * B) / 3 := by positivity
    have hDr : (0 : ℝ) ≤ rhoD v := by
      exact_mod_cast (show 0 ≤ rhoD v by unfold rhoD; positivity)
    rcases hCases with hz | hO | hT | hR
    · simpa only [rhoCosetMin, hz, ite_true, rho_q_disparity] using
        add_nonneg (mul_nonneg hU3 hDr) (mul_nonneg hW3 (sq_nonneg (rhoS v : ℝ)))
    · simp [rhoCosetMin, hO, rho_q_disparity]
      linarith only [mul_le_mul_of_nonneg_left (hDiff (.inl hO)) hU3,
        mul_le_mul_of_nonneg_left (h1 (.inl hO)) hW3]
    · by_cases hs : rhoS v = 0
      · have hpq : (2 : ℝ) ≤ rhoN v := by simpa [hT] using hQr
        simp [rhoCosetMin, hT, rhoQ, hB, hs]
        linarith only [mul_le_mul_of_nonneg_left hpq hU.le, lt_of_not_ge hB]
      · simp [rhoCosetMin, hT, hB, rho_q_disparity]
        linarith only [mul_le_mul_of_nonneg_left (hDiff (.inr hT)) hU3,
          mul_le_mul_of_nonneg_left (h2 hT hs) hW3]
    · by_cases hBig : rhoS v ≤ -3 ∨ 3 ≤ rhoS v
      · have h9 : (9 : ℝ) ≤ (rhoS v : ℝ) ^ 2 := by
          exact_mod_cast rho_int_sq_bound (by decide : (0 : ℤ) ≤ 3) hBig
        simp [rhoCosetMin, hR, hB, rho_q_disparity]
        linarith only [mul_nonneg hU3 hDr, mul_le_mul_of_nonneg_left h9 hW3]
      · have hSmall : rhoS v = -1 ∨ rhoS v = 1 := by omega
        have hS1 : (rhoS v : ℝ) ^ 2 = 1 := by rcases hSmall with hs | hs <;> norm_num [hs]
        have hpq : (3 : ℝ) ≤ rhoN v := by simpa [hR] using hQr
        simp [rhoCosetMin, hR, hB, rhoQ, hS1]
        linarith only [mul_le_mul_of_nonneg_left hpq hU.le, lt_of_not_ge hB]

private theorem rho_odd_coset_attained (A B : ℝ) (v : RVector) :
    ∃ z, rhoParity z v ∧ rhoQ A B z = rhoCosetMin A B (rhoOdd v) := by
  have hRange := rho_odd_bounds v
  have hCases : rhoOdd v = 0 ∨ rhoOdd v = 1 ∨ rhoOdd v = 2 ∨ rhoOdd v = 3 := by omega
  by_cases hB : 0 ≤ B ∧ 2 ≤ rhoOdd v
  · have h2 := hB.2
    obtain ⟨z, hz, hN, hS⟩ := rho_flipped_parity_representative v (by omega)
    refine ⟨z, hz, ?_⟩
    have hVal : rhoOdd v = 2 ∨ rhoOdd v = 3 := by omega
    rcases hVal with hh | hh <;> norm_num [rhoQ, rhoCosetMin, hN, hS, hh, hB.1] <;> ring
  · obtain ⟨z, hz, hN, hS⟩ := rho_odd_parity_representative v
    refine ⟨z, hz, ?_⟩
    rcases hCases with hh | hh | hh | hh
    · norm_num [rhoQ, rhoCosetMin, hN, hS, hh]
    · norm_num [rhoQ, rhoCosetMin, hN, hS, hh]
    · have hn : ¬ 0 ≤ B := fun hhB => hB ⟨hhB, by omega⟩
      norm_num [rhoQ, rhoCosetMin, hN, hS, hh, hn]; ring
    · have hn : ¬ 0 ≤ B := fun hhB => hB ⟨hhB, by omega⟩
      norm_num [rhoQ, rhoCosetMin, hN, hS, hh, hn]; ring

private theorem rho_norm_one_of_odd_one (A B : ℝ) (hU : 0 < A - B)
    (hW : 0 < A + 2 * B) (v : RVector) (hOdd : rhoOdd v = 1) (hV : rhoQ A B v = A) :
    rhoN v = 1 := by
  have hN : (1 : ℝ) ≤ rhoN v := by exact_mod_cast (hOdd ▸ rho_odd_le_norm v)
  have hP := rho_sum_parity v
  have hS : (1 : ℝ) ≤ (rhoS v : ℝ) ^ 2 := by
    exact_mod_cast rho_int_sq_lower (show rhoS v ≠ 0 by omega)
  by_cases hB : 0 ≤ B
  · unfold rhoQ at hV
    have hPos := mul_le_mul_of_nonneg_left hS hB
    have hZ : (rhoN v : ℝ) ≤ 1 := by
      by_contra! h
      nlinarith only [hV, hPos, mul_lt_mul_of_pos_left h hU]
    exact_mod_cast hZ.antisymm hN
  · have hD : (2 : ℝ) ≤ rhoD v := by
      exact_mod_cast rho_disparity_lower v (.inl hOdd)
    have hU3 : 0 < (A - B) / 3 := by positivity
    have hW3 : 0 < (A + 2 * B) / 3 := by positivity
    rw [rho_q_disparity] at hV
    have hDe : (rhoD v : ℝ) = 2 := by
      apply le_antisymm _ hD
      by_contra! h
      linarith only [hV, mul_lt_mul_of_pos_left h hU3,
        mul_le_mul_of_nonneg_left hS hW3.le]
    have hSe : (rhoS v : ℝ) ^ 2 = 1 := by
      apply le_antisymm _ hS
      by_contra! h
      linarith only [hV, mul_lt_mul_of_pos_left h hW3,
        mul_le_mul_of_nonneg_left hD hU3.le]
    have hdInt : rhoD v = 2 := by exact_mod_cast hDe
    have hsInt : rhoS v ^ 2 = 1 := by exact_mod_cast hSe
    have hh := rho_disparity v
    omega

private theorem rho_q_dot (A B : ℝ) (v : RVector) :
    let z := fun i => (v i : ℝ)
    rhoQ A B v = z ⬝ᵥ (primitiveRhombohedralGram A B *ᵥ z) := by
  dsimp only
  unfold rhoQ rhoN rhoS
  push_cast
  norm_num [dotProduct, Matrix.mulVec, primitiveRhombohedralGram, Fin.sum_univ_three]
  ring

private theorem rho_preserves_q (A B : ℝ) (M : RMatrix)
    (h : (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
      primitiveRhombohedralGram A B) (v : RVector) :
    rhoQ A B (M *ᵥ v) = rhoQ A B v := by
  let z := fun i => (v i : ℝ)
  have hC : (fun i => ((M *ᵥ v) i : ℝ)) = cpgCast M *ᵥ z := by
    funext i
    simp [Matrix.mulVec, dotProduct, cpgCast_apply, z]
  rw [rho_q_dot, rho_q_dot, hC]
  change (cpgCast M *ᵥ z) ⬝ᵥ (primitiveRhombohedralGram A B *ᵥ (cpgCast M *ᵥ z)) = _
  rw [dotProduct_comm (cpgCast M *ᵥ z), ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

private theorem rho_mulVec_parity (M : RMatrix) {v w : RVector} (h : rhoParity v w) :
    rhoParity (M *ᵥ v) (M *ᵥ w) := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h0 : v 0 ≡ w 0 [ZMOD 2] := h 0
  have h1 : v 1 ≡ w 1 [ZMOD 2] := h 1
  have h2 : v 2 ≡ w 2 [ZMOD 2] := h 2
  exact ((h0.mul_left (M i 0)).add (h1.mul_left (M i 1))).add (h2.mul_left (M i 2))

private theorem rho_odd_congr {v w : RVector} (h : rhoParity v w) :
    rhoOdd v = rhoOdd w := by
  unfold rhoOdd
  rw [h 0, h 1, h 2]

private theorem rho_gram_det_unit (A B : ℝ) (M : RMatrix) (hG : (primitiveRhombohedralGram A B).PosDef)
    (h : (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
      primitiveRhombohedralGram A B) : IsUnit M.det := by
  have hn : (primitiveRhombohedralGram A B).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit).ne_zero
  have hD := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_transpose, cpgCast_det] at hD
  have hc : (M.det : ℝ) ^ 2 = 1 := by
    apply mul_left_cancel₀ hn
    calc
      _ = (M.det : ℝ) * (primitiveRhombohedralGram A B).det * (M.det : ℝ) := by ring
      _ = _ := by simpa only [mul_one] using hD
  have hI : M.det * M.det = 1 := by exact_mod_cast (show (M.det : ℝ) * M.det = 1 by simpa [pow_two] using hc)
  exact ⟨⟨M.det, M.det, hI, hI⟩, rfl⟩

private theorem rho_column_odd_one (A B : ℝ) (hU : 0 < A - B) (hW : 0 < A + 2 * B)
    (hBCC : A + 3 * B ≠ 0) (hFCC : A ≠ 2 * B) (M : RMatrix)
    (h : (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
      primitiveRhombohedralGram A B) (j : Fin 3) :
    rhoOdd (M *ᵥ Pi.single j 1) = 1 := by
  let e : RVector := Pi.single j 1
  let v := M *ᵥ e
  have hE : rhoOdd e = 1 := by
    fin_cases j <;> norm_num [rhoOdd, e, Pi.single_apply]
  have hEq : rhoQ A B e = A := by
    fin_cases j <;> norm_num [rhoQ, rhoN, rhoS, e, Pi.single_apply]
  have hPos := (primitive_rhombohedral_gram_posDef A B).mpr ⟨hU, hW⟩
  have hUnit := rho_gram_det_unit A B M hPos h
  have hM := Matrix.mul_nonsing_inv M hUnit
  have hMi := Matrix.nonsing_inv_mul M hUnit
  have hQV : rhoQ A B v = A := (rho_preserves_q A B M h e).trans hEq
  obtain ⟨r, hr, hR⟩ := rho_odd_coset_attained A B v
  let w := M⁻¹ *ᵥ r
  have hOut : M *ᵥ w = r := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  have hIn : M⁻¹ *ᵥ v = e := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, hMi, Matrix.one_mulVec]
  have hParity : rhoParity w e := by
    have hp := rho_mulVec_parity M⁻¹ hr
    rw [hIn] at hp
    exact hp
  have hWodd : rhoOdd w = 1 := (rho_odd_congr hParity).trans hE
  have hWnorm : rhoQ A B w = rhoQ A B r := by
    rw [← rho_preserves_q A B M h w, hOut]
  have hLower := rho_odd_coset_lower A B hU hW w
  rw [hWodd, hWnorm, hR] at hLower
  have hA_le : A ≤ rhoCosetMin A B (rhoOdd v) := by simpa [rhoCosetMin] using hLower
  have hMin : rhoCosetMin A B (rhoOdd v) = A :=
    le_antisymm ((rho_odd_coset_lower A B hU hW v).trans_eq hQV) hA_le
  have hRange := rho_odd_bounds v
  have hCases : rhoOdd v = 0 ∨ rhoOdd v = 1 ∨ rhoOdd v = 2 ∨ rhoOdd v = 3 := by omega
  have hA : 0 < A := by linarith
  rcases hCases with hz | ho | ht | hth
  · simp [rhoCosetMin, hz] at hMin
    linarith
  · exact ho
  · by_cases hB : 0 ≤ B
    · simp [rhoCosetMin, ht, hB] at hMin
      exact (hFCC (by linarith)).elim
    · simp [rhoCosetMin, ht, hB] at hMin
      linarith
  · by_cases hB : 0 ≤ B
    · simp [rhoCosetMin, hth, hB] at hMin
      linarith
    · simp [rhoCosetMin, hth, hB] at hMin
      exact (hBCC (by linarith)).elim

private theorem rho_integer_unit_vector (v : RVector) (hN : rhoN v = 1) :
    ∃ (i : Fin 3) (s : ℤ), (s = 1 ∨ s = -1) ∧
      ∀ j, v j = if j = i then s else 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hz
    norm_num [rhoN, hz] at hN
  have hSq : (∑ j : Fin 3, v j ^ 2) = 1 := by simpa only [Fin.sum_univ_three, rhoN] using hN
  have hSplit := Finset.add_sum_erase Finset.univ (fun j : Fin 3 => v j ^ 2) (Finset.mem_univ i)
  rw [hSq] at hSplit
  have hNonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, v j ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
  have hLow := rho_int_sq_lower hi
  have hIs : v i ^ 2 = 1 := by omega
  have hZero : (∑ j ∈ Finset.univ.erase i, v j ^ 2) = 0 := by omega
  refine ⟨i, v i, sq_eq_one_iff.mp hIs, ?_⟩
  intro j
  by_cases hj : j = i
  · simp [hj]
  · have hTerm : v j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp hZero j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    simp [hj, sq_eq_zero_iff.mp hTerm]

private theorem rho_signed_perm_preserves (A B : ℝ) (p : Bool × Equiv.Perm (Fin 3)) :
    (cpgCast (rhombohedralSignedPermutation p))ᵀ * primitiveRhombohedralGram A B *
      cpgCast (rhombohedralSignedPermutation p) = primitiveRhombohedralGram A B := by
  let J : RMatrix := Matrix.of fun _ _ => 1
  let M := rhombohedralSignedPermutation p
  have hI : ∀ p : Bool × Equiv.Perm (Fin 3),
      (rhombohedralSignedPermutation p)ᵀ * rhombohedralSignedPermutation p = 1 := by
    decide +kernel
  have hJ : ∀ p : Bool × Equiv.Perm (Fin 3),
      (rhombohedralSignedPermutation p)ᵀ * J * rhombohedralSignedPermutation p = J := by
    decide +kernel
  have hIR : (cpgCast M)ᵀ * cpgCast M = 1 := by
    simpa only [map_mul, cpgCast_transpose, map_one, M] using congrArg cpgCast (hI p)
  have hJR : (cpgCast M)ᵀ * cpgCast J * cpgCast M = cpgCast J := by
    simpa only [map_mul, cpgCast_transpose, M] using congrArg cpgCast (hJ p)
  have hG : primitiveRhombohedralGram A B =
      (A - B) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + B • cpgCast J := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [primitiveRhombohedralGram, J, cpgCast_apply, Matrix.one_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
  change (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M = _
  rw [hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one, hIR, hJR]

private theorem rho_signed_perm_injective : Function.Injective rhombohedralSignedPermutation := by
  intro p q h
  have hAt (i j : Fin 3) :=
    congrArg (fun M : RMatrix => M i j) h
  have hpq : p.2 = q.2 := by
    apply Equiv.ext
    intro j
    by_contra hn
    have he := hAt (p.2 j) j
    cases hsign : p.1 <;> simp [rhombohedralSignedPermutation, hn, hsign] at he
  have he := hAt (p.2 0) 0
  have hs : p.1 = q.1 := by
    have he' : (if p.1 then (-1 : ℤ) else 1) = (if q.1 then -1 else 1) := by
      simpa [rhombohedralSignedPermutation, hpq] using he
    cases hP : p.1 <;> cases hQ : q.1 <;> simp_all
  exact Prod.ext hs hpq

/-- In the positive-definite range outside the three exceptional ratios,
the integral Gram stabilizer consists exactly of the common-sign permutations. -/
theorem primitive_rhombohedral_gram_stabilizer (A B : ℝ)
    (hU : 0 < A - B) (hW : 0 < A + 2 * B)
    (hBCC : A + 3 * B ≠ 0) (hSC : B ≠ 0) (hFCC : A ≠ 2 * B)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
      primitiveRhombohedralGram A B ↔
      ∃ p : Bool × Equiv.Perm (Fin 3), M = rhombohedralSignedPermutation p := by
  refine ⟨fun h => ?_, fun ⟨p, hp⟩ => ?_⟩
  swap
  · rw [hp]
    exact rho_signed_perm_preserves A B p
  have hA : 0 < A := by linarith
  have hNeg : -A < B := by linarith
  let e (j : Fin 3) : RVector := Pi.single j 1
  have hColN (j : Fin 3) : rhoN (M *ᵥ e j) = 1 := by
    have hO := rho_column_odd_one A B hU hW hBCC hFCC M h j
    have hEq : rhoQ A B (e j) = A := by
      fin_cases j <;> norm_num [rhoQ, rhoN, rhoS, e, Pi.single_apply]
    exact rho_norm_one_of_odd_one A B hU hW _ hO ((rho_preserves_q A B M h (e j)).trans hEq)
  choose f s hs hCol using fun j => rho_integer_unit_vector (M *ᵥ e j) (hColN j)
  have hEntries (i j : Fin 3) : M i j = if i = f j then s j else 0 := by
    have he := hCol j i
    simpa [e, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite] using he
  have hG (i j : Fin 3) : primitiveRhombohedralGram A B i j = if i = j then A else B := by
    fin_cases i <;> fin_cases j <;> rfl
  have hEval (j k : Fin 3) :
      (s j : ℝ) * (s k : ℝ) * (if f j = f k then A else B) = if j = k then A else B := by
    have he := congrArg (fun G : Matrix (Fin 3) (Fin 3) ℝ => G j k) h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cpgCast_apply, hEntries, hG, Int.cast_ite,
      Int.cast_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at he
    have hSum : (∑ i : Fin 3, if i = f k then if i = f j then (s j : ℝ) * A else 0
        else if i = f j then (s j : ℝ) * B else 0) =
        (if f j = f k then A else B) * (s j : ℝ) := by
      rw [Finset.sum_eq_single (f j)]
      · by_cases hEq : f j = f k <;> simp [hEq, mul_comm]
      · intro i _ hi
        simp [hi]
      · simp
    rw [hSum] at he
    simpa only [mul_assoc, mul_left_comm, mul_comm] using he
  have hf : Function.Injective f := by
    intro j k hEq
    by_contra hj
    have hp := hEval j k
    rw [ite_eq_left hEq, ite_eq_right hj] at hp
    rcases hs j with hsJ | hsJ <;> rcases hs k with hsK | hsK <;>
      norm_num [hsJ, hsK] at hp <;> linarith
  have hCommon (j : Fin 3) : s j = s 0 := by
    by_cases hj : j = 0
    · rw [hj]
    have hh := hEval j 0
    rw [ite_eq_right (fun hEq => hj (hf hEq)), ite_eq_right hj] at hh
    rcases hs j with hsJ | hsJ <;> rcases hs 0 with hsK | hsK <;>
      norm_num [hsJ, hsK] at hh ⊢ <;> exact (hSC (by linarith)).elim
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  rcases hs 0 with hPos | hNeg'
  · refine ⟨(false, π), ?_⟩
    ext i j
    simp only [hEntries, rhombohedralSignedPermutation, Matrix.of_apply, hCommon, hPos, Bool.false_eq_true, ite_false]
    rfl
  · refine ⟨(true, π), ?_⟩
    ext i j
    simp only [hEntries, rhombohedralSignedPermutation, Matrix.of_apply, hCommon, hNeg', ite_true]
    rfl

/-- The full integral stabilizer in this range has cardinality twelve. -/
theorem primitive_rhombohedral_gram_stabilizer_card (A B : ℝ)
    (hU : 0 < A - B) (hW : 0 < A + 2 * B)
    (hBCC : A + 3 * B ≠ 0) (hSC : B ≠ 0) (hFCC : A ≠ 2 * B) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
        primitiveRhombohedralGram A B} = 12 := by
  let e : (Bool × Equiv.Perm (Fin 3)) ≃
      {M : RMatrix // (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
        primitiveRhombohedralGram A B} :=
    Equiv.ofBijective (fun p => ⟨rhombohedralSignedPermutation p, rho_signed_perm_preserves A B p⟩)
      ⟨fun p q h => rho_signed_perm_injective (congrArg Subtype.val h), fun M => by
        obtain ⟨p, hp⟩ := (primitive_rhombohedral_gram_stabilizer A B hU hW hBCC hSC hFCC M.val).mp M.property
        exact ⟨p, Subtype.ext hp.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
  decide

end Coelestis.SolidState
