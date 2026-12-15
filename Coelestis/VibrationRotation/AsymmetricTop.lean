import Coelestis.VibrationRotation.SymmetricTop
import Mathlib.Data.Matrix.Basic

/-!
# Integer-J rigid asymmetric rotor and Wang blocks (VR-12)

Use a real fixed-`J` block in the signed-`K` basis, with `ℏ = 1` and the body-fixed
z axis along principal axis a. The diagonal is the symmetric-top formula with
`(B+C)/2` about the transverse axes. The `ΔK=±2` element comes from the squared
ladder operators, multiplied by `(B-C)/4`. This file takes those rigid-rotor
matrix entries as the model. Reflection of both indices leaves each entry
unchanged. Pairing the indices `K, -K` therefore decouples opposite Wang signs,
and the two-step selection rule decouples even and odd sectors. The `K=0`
state is assigned to the even, positive sector. King–Hainer–Cross level
assignment and centrifugal distortion lie outside this fixed-J model.
-/

namespace Coelestis.VibrationRotation

/-- Element coupling the signed projections `K` and `K+2`. -/
noncomputable def asymTopCoupling (J : ℕ) (B C : ℝ) (K : ℤ) : ℝ :=
  ((B - C) / 4) * (symTopLadder J K * symTopLadder J (K + 1))

/-- Rigid asymmetric rotor matrix, with the actual index set `-J, …, J`. -/
noncomputable def asymTopHamiltonian (J : ℕ) (A B C : ℝ) :
    Matrix (Fin (2 * J + 1)) (Fin (2 * J + 1)) ℝ :=
  Matrix.of fun i j =>
    let K := symTopK J i
    let L := symTopK J j
    if K = L then symTopEnergy A ((B + C) / 2) J K
    else if L = K + 2 then asymTopCoupling J B C K
    else if K = L + 2 then asymTopCoupling J B C L
    else 0

private theorem symTopK_rev (J : ℕ) (i : Fin (2 * J + 1)) :
    symTopK J i.rev = -symTopK J i := by
  have hi := i.isLt
  simp [symTopK, Fin.val_rev]
  omega

private theorem asymTopCoupling_reflect (J : ℕ) (B C : ℝ) (K : ℤ) :
    asymTopCoupling J B C (-K - 2) = asymTopCoupling J B C K := by
  have ladder (k : ℤ) : symTopLadder J (-k - 1) = symTopLadder J k := by
    unfold symTopLadder
    congr 1
    push_cast
    ring
  have h₁ : -K - 2 = -(K + 1) - 1 := by omega
  have h₂ : -K - 2 + 1 = -K - 1 := by omega
  unfold asymTopCoupling
  rw [h₂, h₁, ladder, ladder, mul_comm (symTopLadder J (K + 1))]

/-- Simultaneous reversal of both signed projections preserves the rotor matrix. -/
theorem asymTopHamiltonian_reflect (J : ℕ) (A B C : ℝ)
    (i j : Fin (2 * J + 1)) :
    asymTopHamiltonian J A B C i.rev j.rev = asymTopHamiltonian J A B C i j := by
  simp only [asymTopHamiltonian, Matrix.of_apply, symTopK_rev]
  generalize symTopK J i = k
  generalize symTopK J j = l
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;> try omega
  · simp [symTopEnergy]
  all_goals first
    | have he : -l = -k - 2 := by omega
      rw [he, asymTopCoupling_reflect]
    | have he : -k = -l - 2 := by omega
      rw [he, asymTopCoupling_reflect]
    | rfl

private theorem asymTopHamiltonian_parity (J : ℕ) (A B C : ℝ)
    (i j : Fin (2 * J + 1)) (h : symTopK J i % 2 ≠ symTopK J j % 2) :
    asymTopHamiltonian J A B C i j = 0 := by
  simp only [asymTopHamiltonian, Matrix.of_apply]
  split_ifs <;> first | omega | rfl

/-- Matrix element between the unnormalised Wang combinations
`|K⟩ + s |−K⟩` and `|L⟩ + t |−L⟩`. For `K = 0` take just the positive
combination, proportional to `|0⟩`. Normalisation only rescales the entry. -/
noncomputable def asymTopWangEntry (J : ℕ) (A B C : ℝ) (s t : ℝ)
    (i j : Fin (2 * J + 1)) : ℝ :=
  asymTopHamiltonian J A B C i j + t * asymTopHamiltonian J A B C i j.rev +
    s * asymTopHamiltonian J A B C i.rev j + s * t * asymTopHamiltonian J A B C i.rev j.rev

/-- The Wang matrix has zero entries between distinct reflection signs or K parities. -/
theorem asymTopWangEntry_eq_zero (J : ℕ) (A B C : ℝ) (s t : ℝ)
    (i j : Fin (2 * J + 1)) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h : s ≠ t ∨ symTopK J i % 2 ≠ symTopK J j % 2) :
    asymTopWangEntry J A B C s t i j = 0 := by
  unfold asymTopWangEntry
  rcases h with hSign | hParity
  · have hCross := asymTopHamiltonian_reflect J A B C i j.rev
    rw [Fin.rev_rev] at hCross
    rw [hCross, asymTopHamiltonian_reflect]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      first | exact (hSign rfl).elim | ring
  · have hp (k : ℤ) : (-k) % 2 = k % 2 := by omega
    rw [asymTopHamiltonian_parity J A B C i j hParity,
      asymTopHamiltonian_parity J A B C i j.rev (by simpa [symTopK_rev, hp] using hParity),
      asymTopHamiltonian_parity J A B C i.rev j (by simpa [symTopK_rev, hp] using hParity),
      asymTopHamiltonian_reflect, asymTopHamiltonian_parity J A B C i j hParity]
    ring

end Coelestis.VibrationRotation
