import Coelestis.SoftMatter.TubeAnnealedCentroid

/-!
# PS-11 · Original tube survival under the sliding bead dynamics

An original bond label survives exactly while its contour site belongs
to every past occupied window. Site labels are `0,…,N−1` initially, and
newly inserted end bonds always get labels at least `N`, even on a
reversal. Original labels are exhausted precisely when the signed walk
has attained span at least `N`.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private theorem tubeContour_last_step (k : ℕ) (signs : ℕ → Bool) :
    tubeSignedContour (k + 1) signs =
      tubeSignedContour k signs + (if signs k then 1 else -1) := by
  induction k generalizing signs with
  | zero => simp [tubeSignedContour]
  | succ k ih =>
    let p : ℕ → Bool := fun j => signs (j + 1)
    let step : ℤ := if signs 0 then 1 else -1
    change step + tubeSignedContour (k + 1) p =
      (step + tubeSignedContour k p) + (if signs (k + 1) then 1 else -1)
    rw [ih p]
    dsimp only [p]
    ring

private theorem tubeWindowBonds_length (N : ℕ) (hN : 0 < N) (signs : ℕ → Bool) (k : ℕ) :
    (tubeWindowBonds N signs k).length = N := by
  induction k with
  | zero => simp [tubeWindowBonds]
  | succ k ih =>
    cases h : signs k <;> (simp [tubeWindowBonds, h, ih]; omega)

private def tubeBondFits (N i k : ℕ) (signs : ℕ → Bool) : Prop :=
  ∀ t ≤ k, 0 ≤ (i : ℤ) - tubeSignedContour t signs ∧
    (i : ℤ) - tubeSignedContour t signs < N

private theorem tubeBondFits_succ (N i k : ℕ) (signs : ℕ → Bool) :
    tubeBondFits N i (k + 1) signs ↔ tubeBondFits N i k signs ∧
      0 ≤ (i : ℤ) - tubeSignedContour (k + 1) signs ∧
        (i : ℤ) - tubeSignedContour (k + 1) signs < N := by
  refine ⟨fun h => ⟨fun t ht => h t (by omega), h _ (by omega)⟩, ?_⟩
  intro h t ht
  by_cases ht' : t ≤ k
  · exact h.1 t ht'
  · obtain rfl : t = k + 1 := by omega
    exact h.2

private theorem tubeOriginalBond_at_slot (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i < N)
    (signs : ℕ → Bool) (k j : ℕ) :
    (tubeWindowBonds N signs k)[j]? = some i ↔
      tubeBondFits N i k signs ∧ (j : ℤ) = (i : ℤ) - tubeSignedContour k signs := by
  induction k generalizing j with
  | zero =>
    have hFit : tubeBondFits N i 0 signs := by
      intro t ht
      obtain rfl : t = 0 := by omega
      simp [tubeSignedContour]
      omega
    by_cases hj : j < N
    · simp only [tubeWindowBonds, List.getElem?_range hj, Option.some.injEq, hFit, true_and,
        tubeSignedContour, sub_zero, Nat.cast_inj]
    · rw [tubeWindowBonds, List.getElem?_eq_none (by simpa using (not_lt.mp hj))]
      refine ⟨by simp, ?_⟩
      intro h
      simp only [tubeSignedContour, sub_zero] at h
      omega
  | succ k ih =>
    let l := tubeWindowBonds N signs k
    have hLength : l.length = N := tubeWindowBonds_length N hN signs k
    have hFresh : N + k ≠ i := by omega
    have hLast := tubeContour_last_step k signs
    rw [tubeBondFits_succ]
    cases hs : signs k with
    | false =>
      simp only [tubeWindowBonds, hs, Bool.false_eq_true, ↓reduceIte] at hLast ⊢
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, hFresh, false_iff]
        intro h
        obtain hOld := h.1.1 k (Nat.le_refl k)
        omega
      | succ j =>
        simp only [List.getElem?_cons_succ, List.getElem?_dropLast]
        change (if j < l.length - 1 then l[j]? else none) = some i ↔ _
        rw [hLength]
        by_cases hj : j < N - 1
        · rw [ite_eq_left hj, ih]
          constructor
          · rintro ⟨hf, hp⟩
            exact ⟨⟨hf, by omega, by omega⟩, by omega⟩
          · rintro ⟨⟨hf, _, _⟩, hp⟩
            exact ⟨hf, by omega⟩
        · rw [ite_eq_right hj]
          refine ⟨by simp, ?_⟩
          intro h
          omega
    | true =>
      simp only [hs, ↓reduceIte] at hLast
      have hLoc : (tubeWindowBonds N signs (k + 1))[j]? = some i ↔
          j < N - 1 ∧ l[j + 1]? = some i := by
        simp only [tubeWindowBonds, hs, ↓reduceIte]
        change (l.tail ++ [N + k])[j]? = some i ↔ _
        by_cases hj : j < N - 1
        · rw [List.getElem?_append_left (by simpa [hLength] using hj),
            List.getElem?_tail, and_iff_right hj]
        · rw [List.getElem?_append_right (by simpa [hLength] using (not_lt.mp hj))]
          cases h : j - l.tail.length <;> simp [hj, hFresh]
      rw [hLoc, show l[j + 1]? = some i ↔ _ from ih (j + 1)]
      constructor
      · rintro ⟨hj, hf, hp⟩
        exact ⟨⟨hf, by omega, by omega⟩, by omega⟩
      · rintro ⟨⟨hf, _, _⟩, hp⟩
        have hOld := hf k (Nat.le_refl k)
        exact ⟨by omega, hf, by omega⟩

/-- The finite-prefix condition in the physical erasure clock is exactly
the presence of an original bond in the actual chain window. -/
theorem tube_annealed_original_bond_survival (N : ℕ) (hN : 0 < N) (k : ℕ) (signs : ℕ → Bool) :
    (∃ i ∈ tubeWindowBonds N signs k, i < N) ↔
      ∀ i ≤ k, ∀ j ≤ k, tubeSignedContour i signs - tubeSignedContour j signs < (N : ℤ) := by
  constructor
  · rintro ⟨i, hi, hN'⟩ x hx y hy
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hi
    have hf := (tubeOriginalBond_at_slot N hN i hN' signs k j).1 hj
    have hx' := hf.1 x hx
    have hy' := hf.1 y hy
    omega
  · intro h
    let positions := (Finset.range (k + 1)).image (fun j => tubeSignedContour j signs)
    have hZero : (0 : ℤ) ∈ positions := by
      change (0 : ℤ) ∈ (Finset.range (k + 1)).image _
      exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
    let m := positions.max' ⟨0, hZero⟩
    have hmPos : 0 ≤ m := positions.le_max' 0 hZero
    have hmMem : m ∈ positions := positions.max'_mem _
    obtain ⟨t, ht, hm⟩ := Finset.mem_image.mp hmMem
    have htOld : t ≤ k := by simpa using ht
    have hmSmall : m < N := by
      have hspan := h t htOld 0 (Nat.zero_le k)
      simpa only [hm, tubeSignedContour, sub_zero] using hspan
    let i := m.toNat
    have hiCast : (i : ℤ) = m := Int.toNat_of_nonneg hmPos
    have hiBounds : i < N := by omega
    have hiFits : tubeBondFits N i k signs := by
      intro t' ht'
      have htIn : tubeSignedContour t' signs ∈ positions :=
        Finset.mem_image.mpr ⟨t', by simpa using ht', rfl⟩
      have hMax : tubeSignedContour t' signs ≤ m := positions.le_max' _ htIn
      have hspan : m - tubeSignedContour t' signs < N := by simpa only [hm] using h t htOld t' ht'
      omega
    let j := ((i : ℤ) - tubeSignedContour k signs).toNat
    have hjCast : (j : ℤ) = (i : ℤ) - tubeSignedContour k signs :=
      Int.toNat_of_nonneg (hiFits k (Nat.le_refl k)).1
    exact ⟨i, List.mem_iff_getElem?.2
      ⟨j, (tubeOriginalBond_at_slot N hN i hiBounds signs k j).2 ⟨hiFits, hjCast⟩⟩, hiBounds⟩

end Coelestis.SoftMatter
