import Coelestis.Symmetry.CyclicKekuleKernel

/-! # Tests: SY-13 (extension draft) · Zero modes of a cyclic transition state and its two Kekulé products

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Symmetry

open Coelestis.Symmetry Matrix

/-- Diels–Alder type ring (`m = 3`, six orbitals) with unequal bonds has no zero mode. -/
example (x : ZMod 3 → ℝ) (h : ∀ i, 2 * x i + 5 * x (i + 1) = 0) : x = 0 :=
  cyclic_huckel_no_zero_mode_of_odd 3 (by decide) (fun _ => 2) (fun _ => 5) x
    (fun _ => by norm_num) (fun _ => by norm_num) h

/-- Square four-orbital Hückel ring (`m = 2`) has a zero mode. -/
example : ∃ x : ZMod (2 * 1) → ℝ, x ≠ 0 ∧ ∀ i, 1 * x i + 1 * x (i + 1) = 0 :=
  cyclic_huckel_zero_mode_of_even 1

/-- One sign change (Möbius) removes it: the products are `−1` and `1`. -/
example (x : ZMod 2 → ℝ)
    (h : ∀ i, (if i = 0 then (-1 : ℝ) else 1) * x i + 1 * x (i + 1) = 0) : x = 0 := by
  refine cyclic_zero_mode_eq_zero 2 (fun i => if i = 0 then (-1 : ℝ) else 1) (fun _ => 1) x ?_ ?_ h
  · intro i
    dsimp only
    split_ifs <;> norm_num
  · have hProd : ∏ i : ZMod 2, (if i = 0 then (-1 : ℝ) else 1) = -1 := by
      rw [Finset.prod_ite_eq' Finset.univ (0 : ZMod 2) (fun _ => (-1 : ℝ))]
      simp
    rw [hProd]
    norm_num

end CoelestisTest.Symmetry
