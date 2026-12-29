import Coelestis.SolidState.CrystallographicPointGroups

/-!
# SS-11 · Integral Gram stabilizer of a primitive hexagonal lattice

The basal vectors of the primitive basis have equal squared length `A`
and angle 120 degrees, and the perpendicular axis has squared length
`C`. The doubled Gram matrix has basal block `[[2A,-A],[-A,2A]]`
and axial entry `2C`. Both `A` and `C` are positive.

The integral Gram equations prevent mixing of the basal plane and axis.
When the axial length equals the basal length, the odd basal off-diagonal
in normalized doubled units still excludes axis mixing. The resulting
integer blocks give exactly the existing 24-matrix table for `6/mmm`.
This classifies the primitive Gram stabilizer rather than a selected bond
graph or a centering pattern. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Twice the Gram matrix in a primitive 120-degree hexagonal basis. -/
def primitiveHexagonalGram (A C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * A, -A, 0; -A, 2 * A, 0; 0, 0, 2 * C]

private def hexBasalNorm (a b : ℤ) : ℤ := a ^ 2 + b ^ 2 - a * b

private def hexBasalDot (a b c d : ℤ) : ℤ := 2 * a * c + 2 * b * d - a * d - b * c

private def hexMatrix (a b c d e : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, c, 0; b, d, 0; 0, 0, e]

private theorem hexNorm_zero {a b : ℤ} (h : hexBasalNorm a b = 0) :
    a = 0 ∧ b = 0 := by
  unfold hexBasalNorm at h
  have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]
  have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]
  exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩

private theorem hexNorm_integral_lower (a b : ℤ) (h : hexBasalNorm a b ≠ 0) :
    (1 : ℝ) ≤ (hexBasalNorm a b : ℝ) := by
  have hnonneg : 0 ≤ hexBasalNorm a b := by
    unfold hexBasalNorm
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]
  exact_mod_cast (show (1 : ℤ) ≤ hexBasalNorm a b by omega)

private theorem hexUnit_bounds {a b : ℤ} (h : hexBasalNorm a b = 1) :
    (-1 ≤ a ∧ a ≤ 1) ∧ (-1 ≤ b ∧ b ≤ 1) := by
  unfold hexBasalNorm at h
  have ha : a ^ 2 ≤ 2 := by nlinarith [sq_nonneg b, sq_nonneg (a - b)]
  have hb : b ^ 2 ≤ 2 := by nlinarith [sq_nonneg a, sq_nonneg (a - b)]
  have hBound (u : ℤ) (hu : u ^ 2 ≤ 2) : -1 ≤ u ∧ u ≤ 1 := by
    have h : |u| < 2 := by
      by_contra! hh
      have hs := (sq_le_sq' (a := (2 : ℤ)) (b := |u|) (by omega) hh)
      rw [sq_abs] at hs
      norm_num at hs
      omega
    exact (abs_le.mp (show |u| ≤ 1 by omega))
  exact ⟨hBound a ha, hBound b hb⟩

private theorem hex_five_entries_mem {a b c d e : ℤ}
    (hab : hexBasalNorm a b = 1) (hcd : hexBasalNorm c d = 1)
    (hDot : hexBasalDot a b c d = -1) (he : e ^ 2 = 1) :
    hexMatrix a b c d e ∈ cpgHolo true := by
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩⟩ := hexUnit_bounds hab
  obtain ⟨⟨hc₀, hc₁⟩, ⟨hd₀, hd₁⟩⟩ := hexUnit_bounds hcd
  interval_cases a <;> interval_cases b <;> norm_num [hexBasalNorm] at hab <;>
    interval_cases c <;> interval_cases d <;> norm_num [hexBasalNorm] at hcd <;>
      norm_num [hexBasalDot] at hDot
  all_goals rcases sq_eq_one_iff.mp he with rfl | rfl <;> decide +kernel

private def hexBlockConditions (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧
    hexBasalNorm (M 0 0) (M 1 0) = 1 ∧ hexBasalNorm (M 0 1) (M 1 1) = 1 ∧
    hexBasalDot (M 0 0) (M 1 0) (M 0 1) (M 1 1) = -1 ∧ M 2 2 ^ 2 = 1

private instance decHexBlockConditions (M : Matrix (Fin 3) (Fin 3) ℤ) :
    Decidable (hexBlockConditions M) := by
  unfold hexBlockConditions
  infer_instance

private theorem hex_mem_block_conditions (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM : M ∈ cpgHolo true) : hexBlockConditions M := by
  have h : (cpgHolo true).all (fun N => decide (hexBlockConditions N)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h M hM)

private theorem hex_gram_entry (A C : ℝ) (M : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    ((cpgCast M)ᵀ * primitiveHexagonalGram A C * cpgCast M) i j =
      A * (hexBasalDot (M 0 i) (M 1 i) (M 0 j) (M 1 j) : ℝ) +
        2 * C * (M 2 i : ℝ) * (M 2 j : ℝ) := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, primitiveHexagonalGram, cpgCast_apply, hexBasalDot]
  ring

private theorem hex_block_preserves (A C : ℝ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hBlock : hexBlockConditions M) :
    (cpgCast M)ᵀ * primitiveHexagonalGram A C * cpgCast M = primitiveHexagonalGram A C := by
  obtain ⟨hz0, hz1, h02, h12, hQ0, hQ1, hDot, hE⟩ := hBlock
  have hDiag (a b : ℤ) : hexBasalDot a b a b = 2 * hexBasalNorm a b := by
    unfold hexBasalDot hexBasalNorm
    ring
  have hSymm (a b c d : ℤ) : hexBasalDot c d a b = hexBasalDot a b c d := by
    unfold hexBasalDot
    ring
  have hDotRev : hexBasalDot (M 0 1) (M 1 1) (M 0 0) (M 1 0) = -1 :=
    (hSymm _ _ _ _).trans hDot
  have hER : (M 2 2 : ℝ) ^ 2 = 1 := by exact_mod_cast hE
  ext i j
  rw [hex_gram_entry]
  fin_cases i <;> fin_cases j
  · simp [primitiveHexagonalGram, hz0, hDiag, hQ0, mul_comm]
  · simp [primitiveHexagonalGram, hz0, hDot, mul_neg]
  · simp [primitiveHexagonalGram, hz0, h02, h12, hexBasalDot]
  · simp [primitiveHexagonalGram, hz1, hDotRev, mul_neg]
  · simp [primitiveHexagonalGram, hz1, hDiag, hQ1, mul_comm]
  · simp [primitiveHexagonalGram, hz1, h02, h12, hexBasalDot]
  · simp [primitiveHexagonalGram, hz0, h02, h12, hexBasalDot]
  · simp [primitiveHexagonalGram, hz1, h02, h12, hexBasalDot]
  · simp [primitiveHexagonalGram, h02, h12, hexBasalDot, mul_assoc, ← pow_two, hER]

private theorem hex_two_orthogonal_eq_zero {a b c d u v : ℤ}
    (hQ0 : hexBasalNorm a b = 1) (hQ1 : hexBasalNorm c d = 1)
    (hCross : hexBasalDot a b c d = -1) (hU : hexBasalDot a b u v = 0)
    (hV : hexBasalDot c d u v = 0) : u = 0 ∧ v = 0 := by
  have hIdent : 4 * hexBasalNorm a b * hexBasalNorm c d - hexBasalDot a b c d ^ 2 =
      3 * (a * d - b * c) ^ 2 := by
    unfold hexBasalNorm hexBasalDot
    ring
  rw [hQ0, hQ1, hCross] at hIdent
  have hDet : a * d - b * c ≠ 0 := by
    intro h
    rw [h] at hIdent
    norm_num at hIdent
  have hNonzero : 3 * (a * d - b * c) ≠ 0 := mul_ne_zero (by norm_num) hDet
  unfold hexBasalDot at hU hV
  constructor
  · have h : 3 * (a * d - b * c) * u = 0 := by
      linear_combination (2 * d - c) * hU - (2 * b - a) * hV
    exact (mul_eq_zero.mp h).resolve_left hNonzero
  · have h : 3 * (a * d - b * c) * v = 0 := by
      linear_combination (2 * a - b) * hV - (2 * c - d) * hU
    exact (mul_eq_zero.mp h).resolve_left hNonzero

/-- Every integral matrix preserving the Gram form belongs to the listed
hexagonal holohedry, for any pair of positive squared lengths. -/
theorem primitive_hexagonal_gram_stabilizer (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * primitiveHexagonalGram A C * cpgCast M = primitiveHexagonalGram A C ↔
      M ∈ cpgHolo true := by
  refine ⟨fun hM => ?_, fun h => hex_block_preserves A C M (hex_mem_block_conditions M h)⟩
  have hGram (i j : Fin 3) :
      A * (hexBasalDot (M 0 i) (M 1 i) (M 0 j) (M 1 j) : ℝ) +
        2 * C * (M 2 i : ℝ) * (M 2 j : ℝ) = primitiveHexagonalGram A C i j := by
    rw [← hex_gram_entry, hM]
  have hDiag (i : Fin 3) :
      A * (hexBasalNorm (M 0 i) (M 1 i) : ℝ) + C * (M 2 i : ℝ) ^ 2 =
        if i = 2 then C else A := by
    have hDouble : hexBasalDot (M 0 i) (M 1 i) (M 0 i) (M 1 i) =
        2 * hexBasalNorm (M 0 i) (M 1 i) := by
      unfold hexBasalDot hexBasalNorm
      ring
    have hRight : primitiveHexagonalGram A C i i = 2 * (if i = 2 then C else A) := by
      fin_cases i <;> norm_num [primitiveHexagonalGram]
    have h := hGram i i
    rw [hDouble, hRight] at h
    push_cast at h
    linear_combination h / 2
  have hCross : A * (hexBasalDot (M 0 0) (M 1 0) (M 0 1) (M 1 1) : ℝ) +
      2 * C * (M 2 0 : ℝ) * (M 2 1 : ℝ) = -A := by
    simpa [primitiveHexagonalGram] using hGram 0 1
  have hBasalAxial (i : Fin 3) (hi : i = 0 ∨ i = 1) : M 2 i = 0 := by
    by_cases hShort : C < A
    · have hd : A * (hexBasalNorm (M 0 2) (M 1 2) : ℝ) + C * (M 2 2 : ℝ)^2 = C := by
        simpa using hDiag 2
      have hZero : hexBasalNorm (M 0 2) (M 1 2) = 0 := by
        by_contra hQ
        have hG := mul_le_mul_of_nonneg_left (hexNorm_integral_lower _ _ hQ) hA.le
        simp only [mul_one] at hG
        linarith [mul_nonneg hC.le (sq_nonneg (M 2 2 : ℝ))]
      obtain ⟨h02,h12⟩ := hexNorm_zero hZero
      have hE : (M 2 2 : ℝ) ≠ 0 := by
        intro hz
        simp [hZero, hz] at hd
        exact hC.ne' hd.symm
      have hOff : primitiveHexagonalGram A C i 2 = 0 := by
        rcases hi with rfl | rfl <;> rfl
      have h := hGram i 2
      rw [hOff] at h
      simp only [h02, h12, hexBasalDot, mul_zero, zero_add, add_zero, sub_zero,
        Int.cast_zero] at h
      have hR : (M 2 i : ℝ) = 0 :=
        (mul_eq_zero.mp (mul_eq_zero.mp h |>.resolve_right hE)).resolve_left
          (mul_ne_zero two_ne_zero hC.ne')
      exact_mod_cast hR
    · by_contra hz
      have hCA := le_of_not_gt hShort
      have hzInt : (1 : ℤ) ≤ M 2 i ^ 2 := by
        have := sq_pos_of_ne_zero hz
        omega
      have hzSq : (1 : ℝ) ≤ (M 2 i : ℝ)^2 := by exact_mod_cast hzInt
      have hG := mul_le_mul_of_nonneg_left hzSq hC.le
      simp only [mul_one] at hG
      have hd : A * (hexBasalNorm (M 0 i) (M 1 i) : ℝ) + C * (M 2 i : ℝ)^2 = A := by
        have h := hDiag i
        rcases hi with rfl | rfl <;> simpa using h
      have hZero : hexBasalNorm (M 0 i) (M 1 i) = 0 := by
        by_contra hQ
        have hN := mul_le_mul_of_nonneg_left (hexNorm_integral_lower _ _ hQ) hA.le
        simp only [mul_one] at hN
        linarith
      have hEq : A = C := by
        simp [hZero] at hd
        linarith
      obtain ⟨hXi,hYi⟩ := hexNorm_zero hZero
      have hOdd : A * (2 * ((M 2 0 : ℝ) * (M 2 1 : ℝ))) = A * (-1) := by
        have hc := hCross
        rw [← hEq] at hc
        rcases hi with rfl | rfl <;>
          (simp [hXi, hYi, hexBasalDot] at hc; linear_combination hc)
      have hBad : (2 : ℤ) * (M 2 0 * M 2 1) = -1 := by
        exact_mod_cast mul_left_cancel₀ hA.ne' hOdd
      omega
  have h20 := hBasalAxial 0 (Or.inl rfl)
  have h21 := hBasalAxial 1 (Or.inr rfl)
  have hQ0 : hexBasalNorm (M 0 0) (M 1 0) = 1 := by
    have h : A * (hexBasalNorm (M 0 0) (M 1 0) : ℝ) = A * 1 := by simpa [h20] using hDiag 0
    exact_mod_cast mul_left_cancel₀ hA.ne' h
  have hQ1 : hexBasalNorm (M 0 1) (M 1 1) = 1 := by
    have h : A * (hexBasalNorm (M 0 1) (M 1 1) : ℝ) = A * 1 := by simpa [h21] using hDiag 1
    exact_mod_cast mul_left_cancel₀ hA.ne' h
  have hDot : hexBasalDot (M 0 0) (M 1 0) (M 0 1) (M 1 1) = -1 := by
    have h : A * (hexBasalDot (M 0 0) (M 1 0) (M 0 1) (M 1 1) : ℝ) = A * (-1) := by
      simpa [h20, h21] using hCross
    exact_mod_cast mul_left_cancel₀ hA.ne' h
  have hAxDot (i : Fin 3) (hi : i = 0 ∨ i = 1) :
      hexBasalDot (M 0 i) (M 1 i) (M 0 2) (M 1 2) = 0 := by
    have h : A * (hexBasalDot (M 0 i) (M 1 i) (M 0 2) (M 1 2) : ℝ) = A * 0 := by
      have hg := hGram i 2
      rcases hi with rfl | rfl
      · simpa [primitiveHexagonalGram, h20] using hg
      · simpa [primitiveHexagonalGram, h21] using hg
    exact_mod_cast mul_left_cancel₀ hA.ne' h
  obtain ⟨h02,h12⟩ := hex_two_orthogonal_eq_zero hQ0 hQ1 hDot
    (hAxDot 0 (Or.inl rfl)) (hAxDot 1 (Or.inr rfl))
  have hE : M 2 2 ^ 2 = 1 := by
    have h : C * (M 2 2 : ℝ)^2 = C * 1 := by
      simpa [hexBasalNorm, h02, h12] using hDiag 2
    exact_mod_cast mul_left_cancel₀ hC.ne' h
  have hEq : M = hexMatrix (M 0 0) (M 1 0) (M 0 1) (M 1 1) (M 2 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hexMatrix, h20, h21, h02, h12]
  exact hEq.symm ▸ hex_five_entries_mem hQ0 hQ1 hDot hE

/-- The full primitive hexagonal integral Gram stabilizer has order 24. -/
theorem primitive_hexagonal_gram_stabilizer_card (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // (cpgCast M)ᵀ * primitiveHexagonalGram A C *
      cpgCast M = primitiveHexagonalGram A C} = 24 := by
  have hNodup : (cpgHolo true).Nodup := by
    decide +kernel
  have hCard : Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // M ∈ cpgHolo true} = 24 := by
    classical
    let F := (cpgHolo true).toFinset
    let e : {M : Matrix (Fin 3) (Fin 3) ℤ // M ∈ cpgHolo true} ≃ ↥F :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun M => List.mem_toFinset.symm)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    change (cpgHolo true).toFinset.card = 24
    rw [List.toFinset_card_of_nodup hNodup]
    rfl
  let e := Equiv.subtypeEquiv (Equiv.refl (Matrix (Fin 3) (Fin 3) ℤ))
    (fun M => primitive_hexagonal_gram_stabilizer A C hA hC M)
  exact (Nat.card_congr e).trans hCard

end Coelestis.SolidState
