import Coelestis.CriticalPhenomena.SimonLiebFiniteSize

/-!
Tests for CP-45.3–CP-45.5: a known answer for the two-point function and a
three-site witness that the finite-size criterion's hypotheses hold together.
-/

set_option autoImplicit false

open Coelestis.CriticalPhenomena.SimonCut

/-- Known answer: the equal-site two-point function is one in every volume. -/
example (J : Fin 3 × Fin 3 → ℝ) (E : Finset (Fin 3 × Fin 3)) (x : Fin 3) :
    corr J E x x = 1 := by
  have hZ : 0 < ∑ s, weight J E s :=
    Finset.sum_pos (fun s _ => Finset.prod_pos fun e _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [corr, pair, ite_true, one_mul]
  exact div_self hZ.ne'

/-- Known answer: the translated bond of `(0, 1)` under the swap of `0` and `2` is `(2, 1)`. -/
example : bondMap (Equiv.swap (0 : Fin 3) 2) (0, 1) = (2, 1) := by decide

/-- Witness: a three-site lattice with uniform couplings, all bonds, the swaps
as translations and the whole lattice as template satisfies every hypothesis. -/
example (E : Finset (Fin 3 × Fin 3)) (x y : Fin 3) :
    corr (fun _ => 1) E x y ≤
      Real.exp (((if x = y then 0 else 1 : ℕ) / (2 : ℕ) - 1) * Real.log (1 / 2 : ℝ)) := by
  refine simon_lieb_finite_size_criterion (fun _ => 1) (fun _ => zero_le_one) Finset.univ
    (fun x => Equiv.swap 0 x) 0 (fun x => Equiv.swap_apply_left 0 x) (fun _ _ => rfl)
    (fun _ _ => by simp) (fun a b => if a = b then 0 else 1) (by decide)
    (fun x a b => by simp [(Equiv.swap 0 x).injective.eq_iff]) Finset.univ ∅ Finset.univ
    (Finset.mem_univ _) (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun e _ he => absurd (Finset.mem_univ e) he) 2 two_pos
    (fun y _ => by split_ifs <;> norm_num) (fun z hz => absurd hz (Finset.notMem_empty z))
    (1 / 2) (by norm_num) (by norm_num) (by simp) E (Finset.subset_univ E) x y
