import Coelestis.CondensedMatter.BetheManyMagnonContact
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
  let sw := Equiv.swap i j
  let S := betheOrderedPairs m
  let T := S.erase (i, j)
  let flip : Fin m × Fin m → Fin m × Fin m := fun p => (sw p.1, sw p.2)
  have hlt : i < j := by
    change i.val < j.val
    omega
  have hne := ne_of_lt hlt
  have hmem : (i, j) ∈ S := by simp [S, betheOrderedPairs, hlt]
  have hinv (p : Fin m × Fin m) : flip (flip p) = p := by
    rcases p with ⟨x, y⟩
    simp [flip, sw]
  have hpres (p : Fin m × Fin m) (hp : p ∈ T) : flip p ∈ T := by
    rcases p with ⟨x, y⟩
    change (x, y) ∈ (betheOrderedPairs m).erase (i, j) at hp
    change (sw x, sw y) ∈ (betheOrderedPairs m).erase (i, j)
    simp only [Finset.mem_erase, betheOrderedPairs, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hxyne, hxy⟩ := hp
    constructor
    · intro he
      obtain ⟨hx, hy⟩ := Prod.mk.inj he
      have hx' : x = j := by
        simpa [sw] using congrArg sw hx
      have hy' : y = i := by
        simpa [sw] using congrArg sw hy
      rw [hx', hy'] at hxy
      exact (not_lt_of_ge hlt.le) hxy
    · simp only [ne_eq, Prod.mk.injEq] at hxyne
      by_cases hxi : x = i <;> by_cases hxj : x = j <;>
        by_cases hyi : y = i <;> by_cases hyj : y = j <;>
        simp [sw, hxi, hxj, hyi, hyj, Equiv.swap_apply_of_ne_of_ne] <;>
        simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  let P (τ : Equiv.Perm (Fin m)) (p : Fin m × Fin m) :=
    bethePairNumerator (z (τ p.1)) (z (τ p.2))
  have hProd : (∏ p ∈ T, P (sw.trans σ) p) = ∏ p ∈ T, P σ p := by
    refine Finset.prod_bij (fun p _ => flip p) hpres ?_ ?_ (fun _ _ => rfl)
    · intro p _ q _ he
      simpa only [hinv] using congrArg flip he
    · intro p hp
      exact ⟨flip p, hpres p hp, hinv p⟩
  have hFactor (τ : Equiv.Perm (Fin m)) :
      betheScatteringAmplitude z τ =
        ((↑(Equiv.Perm.sign τ) : ℤ) : ℂ) * ((∏ p ∈ T, P τ p) * P τ (i, j)) := by
    unfold betheScatteringAmplitude
    rw [Finset.prod_erase_mul _ _ hmem] <;> rfl
  rw [hFactor σ, hFactor ((Equiv.swap i j).trans σ)]
  change _ + ((↑(Equiv.Perm.sign (sw.trans σ)) : ℤ) : ℂ) *
    ((∏ p ∈ T, P (sw.trans σ) p) * P (sw.trans σ) (i, j)) * _ = _
  rw [hProd, Equiv.Perm.sign_trans, show Equiv.Perm.sign sw = -1 from Equiv.Perm.sign_swap hne]
  simp only [Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one, Int.cast_neg,
    P, Prod.fst, Prod.snd, Equiv.trans_apply, show sw i = j from Equiv.swap_apply_left i j,
    show sw j = i from Equiv.swap_apply_right i j, bethePairNumerator]
  ring

theorem bethe_scattering_wave_contact {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (x : Fin m → ℤ) (i j : Fin m) (hij : i.val + 1 = j.val) (hx : x i = x j) :
    betheBulkWave z (betheScatteringAmplitude z) x +
      betheBulkWave z (betheScatteringAmplitude z)
        (Function.update (Function.update x j (x j + 1)) i (x i + 1)) =
      2 * betheBulkWave z (betheScatteringAmplitude z) (Function.update x j (x j + 1)) := by
  have hne : i ≠ j := by
    intro h
    rw [h] at hij
    omega
  exact bethe_many_magnon_contact z hz (betheScatteringAmplitude z) x i j hne hx
    (fun σ => bethe_scattering_contact_relation z σ i j hij)

end Coelestis.CondensedMatter
