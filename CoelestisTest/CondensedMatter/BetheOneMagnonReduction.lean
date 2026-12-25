import Coelestis.CondensedMatter.BetheOneMagnonReduction

/-! Tests for `BetheOneMagnonReduction` (CD-04).

Witness: the periodic three-site ring `next = finRotate 3` has no fixed site, so the one-magnon
reduction applies to every coefficient function. Known answer: with `J = 2` and the coefficient
function `F` marking the single flip at site `1`, the exchange applied at the single flip at
site `0` equals `1`, both by direct evaluation of the sum and from the reduction theorem. -/

set_option autoImplicit false

open Coelestis.CondensedMatter

example : xxxSingleFlip (0 : Fin 3) ∘ Equiv.swap 0 1 = xxxSingleFlip 1 := by
  rw [xxx_single_flip_exchange, Equiv.swap_apply_left]

private lemma ring3_no_fixed : ∀ i : Fin 3, finRotate 3 i ≠ i := by decide

/-- Coefficient function marking the single flip at site `1`. -/
private noncomputable def markOne : (Fin 3 → Bool) → ℂ :=
  fun s => if s = xxxSingleFlip 1 then 1 else 0

/-- Known answer by direct evaluation of the three bond exchanges. -/
example : xxxPeriodicExchange (finRotate 3) 2 markOne (xxxSingleFlip 0) = 1 := by
  have h0 : xxxSingleFlip (0 : Fin 3) ∘ Equiv.swap 0 (finRotate 3 0) = xxxSingleFlip 1 := by
    decide
  have h1 : xxxSingleFlip (0 : Fin 3) ∘ Equiv.swap 1 (finRotate 3 1) = xxxSingleFlip 0 := by
    decide
  have h2 : xxxSingleFlip (0 : Fin 3) ∘ Equiv.swap 2 (finRotate 3 2) = xxxSingleFlip 2 := by
    decide
  have hne0 : xxxSingleFlip (0 : Fin 3) ≠ xxxSingleFlip 1 := by decide
  have hne2 : xxxSingleFlip (2 : Fin 3) ≠ xxxSingleFlip 1 := by decide
  rw [xxxPeriodicExchange, Fin.sum_univ_three, h0, h1, h2]
  simp [markOne, hne0, hne2]

/-- Witness: the reduction theorem on the three-site ring gives the same value `1`. -/
example : xxxPeriodicExchange (finRotate 3) 2 markOne (xxxSingleFlip 0) = 1 := by
  rw [xxx_periodic_exchange_one_magnon (finRotate 3) ring3_no_fixed 2 markOne 0]
  have hs : (finRotate 3).symm 0 = 2 := by decide
  have hn : finRotate 3 0 = 1 := by decide
  have hne0 : xxxSingleFlip (0 : Fin 3) ≠ xxxSingleFlip 1 := by decide
  have hne2 : xxxSingleFlip (2 : Fin 3) ≠ xxxSingleFlip 1 := by decide
  simp [hs, hn, markOne, hne0, hne2]
