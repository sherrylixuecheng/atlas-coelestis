import Mathlib

/-!
# GR-15 · Dimension cutoff for normal-tensor coefficients

Once a normal-tensor derivative has the repeated-index vanishing
property in all slots, nonzero components use each coordinate at most
twice. The coefficient of degree k in the metric second derivatives
has 4k+2 slots, counting its two free indices. This gives the sharp
necessary dimension 2k+1 for such a coefficient. The full symmetry
derivation for general natural tensors remains a separate step.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- More than twice as many slots as coordinates forces a triple repeat. -/
theorem lovelock_three_slots_of_dimension {m n : ℕ} (hDim : 2 * n < m)
    (a : Fin m → Fin n) :
    ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i = a j ∧ a i = a k := by
  classical
  by_contra h
  let fiber (v : Fin n) := Finset.univ.filter (fun i : Fin m => a i = v)
  have hCard (v : Fin n) : (fiber v).card ≤ 2 := by
    by_contra! hToo
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hToo
    have hi' : a i = v := (Finset.mem_filter.mp hi).2
    have hj' : a j = v := (Finset.mem_filter.mp hj).2
    have hk' : a k = v := (Finset.mem_filter.mp hk).2
    exact h ⟨i, j, k, hij, hik, hjk, hi'.trans hj'.symm, hi'.trans hk'.symm⟩
  have hTotal : m = ∑ v : Fin n, (fiber v).card := by
    simpa [fiber] using
      (Finset.card_eq_sum_card_fiberwise (f := a) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
  have hBound : (∑ v : Fin n, (fiber v).card) ≤ ∑ _ : Fin n, 2 :=
    Finset.sum_le_sum (fun v _ => hCard v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hBound
  omega

/-- The degree-k coefficient vanishes when repeated slots force zero
and the dimension is below 2k+1. -/
theorem lovelock_normal_coefficient_dimension_cutoff {n k : ℕ}
    (hDim : n < 2 * k + 1) (C : (Fin (4 * k + 2) → Fin n) → ℝ)
    (hRepeat : ∀ a i j l, i ≠ j → i ≠ l → j ≠ l → a i = a j → a i = a l → C a = 0)
    (a : Fin (4 * k + 2) → Fin n) : C a = 0 := by
  obtain ⟨i, j, l, hij, hil, hjl, hEqual, hEqual'⟩ :=
    lovelock_three_slots_of_dimension (by omega) a
  exact hRepeat a i j l hij hil hjl hEqual hEqual'

end Coelestis.GeneralRelativity
