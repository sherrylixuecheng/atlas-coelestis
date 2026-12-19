import CoelestisStatements.CondensedMatter.BetheScatteringAmplitudes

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
  sorry

/-- The coordinate Bethe wave satisfies the interacting difference equation at
all ordered configurations, including clusters of more than two magnons. -/
theorem bethe_line_hamiltonian_wave {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (x : Fin m → ℤ) :
    betheLineHamiltonian (betheBulkWave z (betheScatteringAmplitude z)) x =
      (∑ j, (z j + (z j)⁻¹ - 2)) * betheBulkWave z (betheScatteringAmplitude z) x := by
  sorry

end Coelestis.CondensedMatter
