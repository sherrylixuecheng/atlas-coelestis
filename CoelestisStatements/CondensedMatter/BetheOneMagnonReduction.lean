import Mathlib

/-!
# CD-04 · Spin-exchange reduction to the one-magnon coordinate operator

Represent the spin basis by Boolean configurations. In the one-down-spin
sector, a bond exchange moves the marked site by the corresponding
transposition. In the periodic exchange Hamiltonian with the polarized
energy subtracted, only the two links incident to that site contribute.
This yields the coordinate operator used for the one-magnon Bethe wave.
The multi-magnon sector and Bethe completeness require separate arguments.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- A single marked spin in a Boolean spin basis. -/
def xxxSingleFlip {ι : Type*} [DecidableEq ι] (x : ι) : ι → Bool :=
  fun y => decide (y = x)

/-- Shifted XXX spin exchange written on coefficient functions. -/
noncomputable def xxxPeriodicExchange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : Equiv.Perm ι) (J : ℝ) (F : (ι → Bool) → ℂ) (s : ι → Bool) : ℂ :=
  (J : ℂ) / 2 * ∑ i, (F (s ∘ Equiv.swap i (next i)) - F s)

/-- A bond exchange acts on the position of the single flip by transposition. -/
theorem xxx_single_flip_exchange {ι : Type*} [DecidableEq ι] (x i j : ι) :
    xxxSingleFlip x ∘ Equiv.swap i j = xxxSingleFlip (Equiv.swap i j x) := by
  sorry

/-- Restriction of the spin exchange sum to the one-magnon coordinate. -/
theorem xxx_periodic_exchange_one_magnon {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : Equiv.Perm ι) (hnext : ∀ i, next i ≠ i)
    (J : ℝ) (F : (ι → Bool) → ℂ) (x : ι) :
    xxxPeriodicExchange next J F (xxxSingleFlip x) =
      (J : ℂ) / 2 * (F (xxxSingleFlip (next.symm x)) + F (xxxSingleFlip (next x)) -
        2 * F (xxxSingleFlip x)) := by
  sorry

end Coelestis.CondensedMatter
