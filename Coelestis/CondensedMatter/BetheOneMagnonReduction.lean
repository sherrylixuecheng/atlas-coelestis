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
  funext y
  have he : Equiv.swap i j y = x ↔ y = Equiv.swap i j x := by
    constructor
    · intro h
      simpa only [Equiv.swap_apply_self] using congrArg (Equiv.swap i j) h
    · intro h
      simpa only [Equiv.swap_apply_self] using congrArg (Equiv.swap i j) h
  simpa [xxxSingleFlip, Function.comp_def, he]

/-- Restriction of the spin exchange sum to the one-magnon coordinate. -/
theorem xxx_periodic_exchange_one_magnon {ι : Type*} [Fintype ι] [DecidableEq ι]
    (next : Equiv.Perm ι) (hnext : ∀ i, next i ≠ i)
    (J : ℝ) (F : (ι → Bool) → ℂ) (x : ι) :
    xxxPeriodicExchange next J F (xxxSingleFlip x) =
      (J : ℂ) / 2 * (F (xxxSingleFlip (next.symm x)) + F (xxxSingleFlip (next x)) -
        2 * F (xxxSingleFlip x)) := by
  let prev := next.symm x
  have hp : next prev = x := next.apply_symm_apply x
  have hxp : x ≠ prev := by
    intro h
    exact hnext prev (hp.trans h)
  let G (i : ι) := F (xxxSingleFlip (Equiv.swap i (next i) x)) - F (xxxSingleFlip x)
  have hS : (∑ i ∈ (Finset.univ.erase x).erase prev, G i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hip : i ≠ prev := (Finset.mem_erase.mp hi).1
    have hix : i ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hni : x ≠ next i := by
      intro h
      exact hip (next.injective (h.symm.trans hp.symm))
    simp [G, Equiv.swap_apply_of_ne_of_ne hix.symm hni]
  have hprev : prev ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hxp.symm, Finset.mem_univ _⟩
  have hGx : G x = F (xxxSingleFlip (next x)) - F (xxxSingleFlip x) := by
    simp [G]
  have hGp : G prev = F (xxxSingleFlip prev) - F (xxxSingleFlip x) := by
    dsimp [G]
    rw [hp, Equiv.swap_apply_right]
  simp only [xxxPeriodicExchange, xxx_single_flip_exchange]
  change (J : ℂ) / 2 * (∑ i, G i) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x), ← Finset.sum_erase_add _ _ hprev,
    hS, hGx, hGp]
  ring

end Coelestis.CondensedMatter
