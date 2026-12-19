import Coelestis.CondensedMatter.BetheManyMagnonBulk

/-!
# CD-04 · Pairwise contact condition in the many-magnon ansatz

For adjacent magnons at positions x and x+1, the omitted two
colliding hops must contribute twice the amplitude at the actual
configuration. In the permutation sum the terms cancel in pairs
under the swap of the assigned momenta. The amplitude relation is
explicit. Winding and eigenstate completeness remain separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem bethe_many_magnon_contact {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) (i j : Fin m) (hij : i ≠ j)
    (hx : x i = x j)
    (hscatter : ∀ σ : Equiv.Perm (Fin m),
      c σ * (1 + z (σ i) * z (σ j) - 2 * z (σ j)) +
      c ((Equiv.swap i j).trans σ) * (1 + z (σ i) * z (σ j) - 2 * z (σ i)) = 0) :
    betheBulkWave z c x +
      betheBulkWave z c
        (Function.update (Function.update x j (x j + 1)) i (x i + 1)) =
      2 * betheBulkWave z c (Function.update x j (x j + 1)) := by
  classical
  let sw := Equiv.swap i j
  let τ : Equiv.Perm (Equiv.Perm (Fin m)) :=
    { toFun := fun σ => sw.trans σ
      invFun := fun σ => sw.trans σ
      left_inv := by intro σ; ext k; simp [sw]
      right_inv := by intro σ; ext k; simp [sw] }
  have hxsw (k : Fin m) : x (sw k) = x k := by
    by_cases hi : k = i
    · subst k
      simpa [sw] using hx.symm
    by_cases hj : k = j
    · subst k
      simpa [sw] using hx
    simp [sw, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hmono (σ : Equiv.Perm (Fin m)) :
      betheBulkMonomial z (τ σ) x = betheBulkMonomial z σ x := by
    unfold betheBulkMonomial
    calc
      _ = ∏ k, z (σ (sw k)) ^ x (sw k) :=
        Finset.prod_congr rfl fun k _ => by simp [τ, hxsw]
      _ = _ := Equiv.prod_comp sw (fun k => z (σ k) ^ x k)
  let F (σ : Equiv.Perm (Fin m)) :=
    c σ * (1 + z (σ i) * z (σ j) - 2 * z (σ j)) * betheBulkMonomial z σ x
  have hc (σ : Equiv.Perm (Fin m)) : F σ + F (τ σ) = 0 := by
    have hi : τ σ i = σ j := by simp [τ, sw]
    have hj : τ σ j = σ i := by simp [τ, sw]
    dsimp only [F]
    rw [hi, hj, hmono, mul_comm (z (σ j)) (z (σ i)), ← add_mul]
    simp [τ, sw, hscatter σ]
  have hsum : ∑ σ, F σ = 0 := by
    have h : ∑ σ, (F σ + F (τ σ)) = 0 := by simp [hc]
    rw [Finset.sum_add_distrib, Equiv.sum_comp τ F] at h
    linear_combination h / 2
  apply sub_eq_zero.mp
  unfold betheBulkWave
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro σ _
  have hshift : betheBulkMonomial z σ
      (Function.update (Function.update x j (x j + 1)) i (x i + 1)) =
      betheBulkMonomial z σ x * z (σ j) * z (σ i) := by
    have hu : Function.update x j (x j + 1) i = x i := Function.update_of_ne hij _ _
    calc
      _ = betheBulkMonomial z σ (Function.update (Function.update x j (x j + 1))
            i (Function.update x j (x j + 1) i + 1)) := by rw [hu]
      _ = _ := by
        rw [bethe_bulk_monomial_shift z hz, bethe_bulk_monomial_shift z hz, zpow_one, zpow_one]
  rw [hshift, bethe_bulk_monomial_shift z hz, zpow_one]
  dsimp [F]
  ring

end Coelestis.CondensedMatter