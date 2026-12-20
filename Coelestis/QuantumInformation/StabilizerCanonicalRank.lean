import Coelestis.QuantumInformation.StabilizerBinaryPivot

/-!
# QI-125 · Canonical-form rank improvement

A finite binary stabilizer row records its X and Z bits at each qubit.  The
Aaronson--Gottesman canonical-form argument increases the rank of the X block
by applying a Hadamard at a column where the row has a Z bit and no X bit.
This file isolates that finite rank step.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

abbrev XBits (n : ℕ) := Fin n → Bool
abbrev ZBits (n : ℕ) := Fin n → Bool

structure BinaryXZRow (n : ℕ) where
  x : XBits n
  z : ZBits n


def xSupport {n : ℕ} (r : BinaryXZRow n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => r.x j)

def zOnlySupport {n : ℕ} (r : BinaryXZRow n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => r.z j && ! r.x j)

def hadamardAt {n : ℕ} (r : BinaryXZRow n) (q : Fin n) : BinaryXZRow n :=
  { x := Function.update r.x q (r.z q)
    z := Function.update r.z q (r.x q) }

theorem hadamardAt_x_at_zOnly {n : ℕ} (r : BinaryXZRow n) (q : Fin n)
    (hqz : r.z q = true) (hqx : r.x q = false) :
    (hadamardAt r q).x q = true := by
  simp [hadamardAt, hqz]

theorem hadamardAt_x_unchanged_off {n : ℕ} (r : BinaryXZRow n) (q j : Fin n)
    (hjq : j ≠ q) :
    (hadamardAt r q).x j = r.x j := by
  simp [hadamardAt, hjq]

theorem xSupport_hadamardAt_card_succ {n : ℕ} (r : BinaryXZRow n) (q : Fin n)
    (hqz : r.z q = true) (hqx : r.x q = false) :
    (xSupport (hadamardAt r q)).card = (xSupport r).card + 1 := by
  classical
  have hmem : q ∉ xSupport r := by
    simp [xSupport, hqx]
  have hset : xSupport (hadamardAt r q) = insert q (xSupport r) := by
    ext j
    by_cases hj : j = q
    · subst j
      simp [xSupport, hadamardAt, hqz, hqx]
    · simp only [xSupport, hadamardAt, Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Function.update, hj]
  rw [hset]
  exact Finset.card_insert_of_notMem hmem

/-- If the X block is not full and a missing-X column carries Z, Hadamard raises
its finite X-support rank by one. -/
theorem exists_hadamard_rank_step {n : ℕ} (r : BinaryXZRow n)
    (hqr : ∃ q, r.z q = true ∧ r.x q = false) :
    ∃ q, (xSupport (hadamardAt r q)).card = (xSupport r).card + 1 := by
  rcases hqr with ⟨q, hqz, hqx⟩
  exact ⟨q, xSupport_hadamardAt_card_succ r q hqz hqx⟩

end Coelestis.QuantumInformation
