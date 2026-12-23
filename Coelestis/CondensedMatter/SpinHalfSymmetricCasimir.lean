import Coelestis.CondensedMatter.HeisenbergModel
import Mathlib

/-!
# CD-84 · Saturated total spin of a permutation-invariant spin state (part of CD-11)

For `N` occupied spin-half sites, a state fixed by every two-site spin
exchange has the saturated total-spin-square eigenvalue
`(N/2) (N/2 + 1)`. The proof uses the single-site Pauli squares and
the Dirac exchange identity. This applies to a constant-amplitude spin
fiber in the one-hole construction after identifying its occupied
sites with `Fin N`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

private theorem symmetricCasimir_self_dot {N : ℕ} (i : Fin N) (v : Config N → ℂ) :
    heisenbergSpinDot i i v = (3 / 4 : ℂ) • v := by
  funext s
  simp only [heisenbergSpinDot, Fin.sum_univ_succ, spinOp, siteOp, Pi.smul_apply, smul_eq_mul]
  have hcases : s i = 0 ∨ s i = 1 := by
    generalize s i = b
    fin_cases b <;> decide
  have hup (b : Fin 2) (hb : b = s i) : Function.update s i b = s := by
    rw [hb, Function.update_eq_self]
  rcases hcases with hs | hs <;>
    norm_num [hs, spinHalf, hup _ hs.symm] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private theorem symmetricCasimir_total_dot {N : ℕ} :
    (totalSpinSq : Module.End ℂ (Config N → ℂ)) = ∑ i, ∑ j, heisenbergSpinDot i j := by
  let f (a : Fin 3) (i j : Fin N) := spinOp i a * spinOp j a
  calc
    _ = ∑ a, ∑ i, ∑ j, f a i j := by
      simp only [totalSpinSq, totalSpin, f]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ i, ∑ a, ∑ j, f a i j :=
      Finset.sum_comm (f := fun a i => ∑ j, f a i j)
    _ = ∑ i, ∑ j, ∑ a, f a i j :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm (f := fun a j => f a i j)
    _ = _ := rfl

/-- Exchange symmetry forces maximal total spin on a spin-half fiber. -/
theorem spin_half_symmetric_casimir {N : ℕ} (v : Config N → ℂ)
    (hSym : ∀ i j, swapOp i j v = v) :
    totalSpinSq v = (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • v := by
  have hpair (i j : Fin N) (s : Config N) :
      heisenbergSpinDot i j v s = (1 / 4 : ℂ) * v s +
        if j = i then (1 / 2 : ℂ) * v s else 0 := by
    by_cases h : j = i
    · subst j
      rw [symmetricCasimir_self_dot]
      simp only [eq_self, ite_true, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [spinDot_eq_swap (Ne.symm h)]
      simp only [hSym, ite_eq_right h, add_zero, LinearMap.smul_apply, LinearMap.sub_apply,
        one_apply_eq_self, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  rw [symmetricCasimir_total_dot]
  funext s
  simp only [LinearMap.sum_apply, Finset.sum_apply, hpair, Finset.sum_add_distrib, Pi.smul_apply,
    smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp <;> ring

end Coelestis.CondensedMatter
