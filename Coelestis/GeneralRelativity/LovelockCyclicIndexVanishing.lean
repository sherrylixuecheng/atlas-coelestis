import Mathlib

/-!
# GR-15 · Repeated-index vanishing from cyclic identities

The normal-tensor argument uses cyclic identities across neighboring index
pairs. With three coincident indices in two pairs, the cyclic sum is
three copies of one component. With one coincident index in each of three
pairs, one cyclic term vanishes by the first case and the other two
agree by pair symmetry. The identities are assumed for the selected
slots. Their derivation from tensor naturality and the divergence condition
is outside this coordinate-algebra calculation.
-/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

/-- Cyclic symmetry kills a component with three equal cycled indices. -/
theorem lovelock_cyclic_three_equal {ι : Type*} (F : ι → ι → ι → ι → ℝ)
    (hCycle : ∀ a b c d, F a b c d + F a c d b + F a d b c = 0)
    (a r : ι) : F a r r r = 0 := by
  linarith only [hCycle a r r r]

/-- A cyclic relation and pair symmetry reduce three singly repeated slots
to the case with a fully repeated adjacent triple. -/
theorem lovelock_cyclic_three_pairs {ι : Type*} (F : ι → ι → ι → ι → ι → ι → ℝ)
    (hSwap : ∀ a b c d e f, F a b c d e f = F a b d c e f)
    (hPair : ∀ a b c d e f, F a b c d e f = F a b e f c d)
    (hCycleFirst : ∀ a b c d e f,
      F a b c d e f + F a c d b e f + F a d b c e f = 0)
    (hCycleNext : ∀ a b c d e f,
      F a b c d e f + F a b c e f d + F a b c f d e = 0)
    (a b c r : ι) : F a r b r c r = 0 := by
  have hTriple : F a b r r c r = 0 := by
    rw [hPair a b r r c r]
    exact lovelock_cyclic_three_equal
      (fun i j k l => F a b i j k l) (hCycleNext a b) c r
  have h := hCycleFirst a r b r c r
  rw [hTriple, ← hSwap a r b r c r] at h
  linarith

end Coelestis.GeneralRelativity
