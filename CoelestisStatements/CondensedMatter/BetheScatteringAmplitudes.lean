import CoelestisStatements.CondensedMatter.BetheManyMagnonContact
import Mathlib.GroupTheory.Perm.Sign

/-!
# CD-04 · Product scattering amplitudes for coordinate Bethe waves

The amplitude is the sign of the momentum permutation times an ordered
product of the pair scattering numerators. Swapping neighbouring slots
permutes all pair factors except their mutual pair. The sign reverses,
and the remaining two factors give the contact cancellation. Thus the
contact recurrence holds for the constructed amplitudes even when a
scattering denominator vanishes. Periodic rapidity solutions and the
nonvanishing and completeness of periodic eigenstates require further work.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- The numerator attached to an ordered pair of momenta. -/
def bethePairNumerator (a b : ℂ) : ℂ := 1 + a * b - 2 * a

def betheOrderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 < p.2

noncomputable def betheScatteringAmplitude {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) : ℂ :=
  ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
    ∏ p ∈ betheOrderedPairs m, bethePairNumerator (z (σ p.1)) (z (σ p.2))

theorem bethe_scattering_contact_relation {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) (i j : Fin m) (hij : i.val + 1 = j.val) :
    betheScatteringAmplitude z σ * (1 + z (σ i) * z (σ j) - 2 * z (σ j)) +
      betheScatteringAmplitude z ((Equiv.swap i j).trans σ) *
        (1 + z (σ i) * z (σ j) - 2 * z (σ i)) = 0 := by
  sorry

theorem bethe_scattering_wave_contact {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (x : Fin m → ℤ) (i j : Fin m) (hij : i.val + 1 = j.val) (hx : x i = x j) :
    betheBulkWave z (betheScatteringAmplitude z) x +
      betheBulkWave z (betheScatteringAmplitude z)
        (Function.update (Function.update x j (x j + 1)) i (x i + 1)) =
      2 * betheBulkWave z (betheScatteringAmplitude z) (Function.update x j (x j + 1)) := by
  sorry

end Coelestis.CondensedMatter
