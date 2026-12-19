import Coelestis.CondensedMatter.BetheScatteringAmplitudes

/-!
# CD-04 · Interacting many-magnon coordinate Hamiltonian on the integer line

On strictly ordered positions, subtract the two blocked hops and their
diagonal terms for each occupied nearest-neighbor bond. The product
scattering amplitudes make the whole correction vanish on the Bethe wave,
including configurations with several consecutive occupied sites. The
remaining free difference operator gives the sum of the rapidity
dispersions. Periodic spin-basis identification and completeness require
separate arguments.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Occupied nearest-neighbor bonds, indexed by their two ordered slots. -/
def betheLineContacts {m : ℕ} (x : Fin m → ℤ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1.val + 1 = p.2.val ∧ x p.2 = x p.1 + 1

/-- Shifted coordinate exchange in units of J/2, with both blocked moves
removed on every bond between adjacent magnons. -/
noncomputable def betheLineHamiltonian {m : ℕ} (F : (Fin m → ℤ) → ℂ) (x : Fin m → ℤ) : ℂ :=
  (∑ j, (F (Function.update x j (x j + 1)) +
    F (Function.update x j (x j + -1)) - 2 * F x)) -
  ∑ p ∈ betheLineContacts x, (F (Function.update x p.1 (x p.1 + 1)) +
    F (Function.update x p.2 (x p.2 + -1)) - 2 * F x)

/-- In an ordered chart every collision of neighboring sites is detected by the contact set. -/
theorem bethe_line_contacts_iff {m : ℕ} {x : Fin m → ℤ}
    (hx : StrictMono x) (i j : Fin m) :
    (i, j) ∈ betheLineContacts x ↔ x j = x i + 1 := by
  simp only [betheLineContacts, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst, Prod.snd]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hij : i < j := by
    by_contra hn
    have hle := hx.monotone (le_of_not_gt hn)
    omega
  change i.val < j.val at hij
  by_contra hn
  let k : Fin m := ⟨i.val + 1, by omega⟩
  have hik := hx (show i < k from Nat.lt_succ_self _)
  have hkj := hx (show k < j by change i.val + 1 < j.val; omega)
  omega

/-- The coordinate Bethe wave satisfies the interacting difference equation at
all ordered configurations, including clusters of more than two magnons. -/
theorem bethe_line_hamiltonian_wave {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (x : Fin m → ℤ) :
    betheLineHamiltonian (betheBulkWave z (betheScatteringAmplitude z)) x =
      (∑ j, (z j + (z j)⁻¹ - 2)) * betheBulkWave z (betheScatteringAmplitude z) x := by
  classical
  let F := betheBulkWave z (betheScatteringAmplitude z)
  have hremove : (∑ p ∈ betheLineContacts x,
      (F (Function.update x p.1 (x p.1 + 1)) +
        F (Function.update x p.2 (x p.2 + -1)) - 2 * F x)) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hp
    obtain ⟨hij, hx⟩ : i.val + 1 = j.val ∧ x j = x i + 1 :=
      (Finset.mem_filter.mp hp).2
    have hne : i ≠ j := by
      intro h
      rw [h] at hij
      omega
    let y := Function.update x j (x j + -1)
    have hyj : y j = x i := by simp [y] <;> omega
    have hyi : y i = x i := Function.update_of_ne hne _ _
    have hyx : Function.update y j (y j + 1) = x := by
      dsimp [y]
      rw [Function.update_self, Function.update_idem]
      have h : x j + -1 + 1 = x j := by omega
      rw [h]
      exact Function.update_eq_self j x
    have h := bethe_scattering_wave_contact z hz y i j hij (hyi.trans hyj.symm)
    change F y + F (Function.update (Function.update y j (y j + 1)) i (y i + 1)) =
      2 * F (Function.update y j (y j + 1)) at h
    rw [hyx, hyi] at h
    change F (Function.update x i (x i + 1)) + F y - 2 * F x = 0
    linear_combination h
  unfold betheLineHamiltonian
  rw [hremove, sub_zero]
  exact bethe_many_magnon_bulk z hz (betheScatteringAmplitude z) x

end Coelestis.CondensedMatter
