import Coelestis.QuantumInformation.StabilizerCanonicalRank

/-!
# QI-125 · Finite termination of the canonical-form rank loop

This is the finite arithmetic part of the Aaronson--Gottesman canonical-form
argument.  A successful Hadamard step raises the X-block rank by one, and the
rank is bounded by the number of qubits.  The lemmas below package the resulting
termination without assuming a nonexistent infinite limit.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

theorem rank_after_successful_steps {n k t : ℕ} (hkn : k ≤ n) :
    k + (n - k) = n := by omega

theorem rank_loop_reaches_full {n k : ℕ} (hkn : k ≤ n)
    (rank : ℕ → ℕ) (h0 : rank 0 = k)
    (hstep : ∀ i, i < n - k → rank (i + 1) = rank i + 1)
    (hbound : ∀ i, rank i ≤ n) :
    rank (n - k) = n := by
  have hiter : ∀ t, t ≤ n - k → rank t = k + t := by
    intro t ht
    induction t with
    | zero => simpa using h0
    | succ t iht =>
        have hlt : t < n - k := Nat.lt_of_succ_le ht
        rw [hstep t hlt, iht (Nat.le_of_lt hlt)]
        simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hiter (n - k) (le_rfl)]
  omega

theorem hadamard_rank_loop_terminates {n k : ℕ} (hkn : k ≤ n)
    (rank : ℕ → ℕ) (h0 : rank 0 = k)
    (hstep : ∀ i, i < n - k → rank (i + 1) = rank i + 1)
    (hbound : ∀ i, rank i ≤ n)
    (hmono : ∀ t, n - k ≤ t → rank (n - k) ≤ rank t) :
    ¬ ∃ i, n - k < i ∧ rank i < n := by
  intro h
  obtain ⟨i, hi, hri⟩ := h
  have hfull : rank (n - k) = n :=
    rank_loop_reaches_full hkn rank h0 hstep hbound
  have := hmono i (Nat.le_of_lt hi)
  omega

end Coelestis.QuantumInformation
