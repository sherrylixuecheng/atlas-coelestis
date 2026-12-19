import Coelestis.CondensedMatter.BetheScatteringAmplitudes

/-! # CD-04 · Nonzero ordered amplitude and an adjacent contact witness -/

set_option autoImplicit false
open Coelestis.CondensedMatter

private def twoMomenta (i : Fin 2) : ℂ := if i = 0 then 2 else 1

example : betheScatteringAmplitude twoMomenta (Equiv.refl (Fin 2)) = -1 := by
  have hp : betheOrderedPairs 2 = {(0, 1)} := by decide
  norm_num [betheScatteringAmplitude, hp, bethePairNumerator, twoMomenta]

example :
    betheScatteringAmplitude twoMomenta (Equiv.refl (Fin 2)) *
        (1 + twoMomenta 0 * twoMomenta 1 - 2 * twoMomenta 1) +
      betheScatteringAmplitude twoMomenta (Equiv.swap 0 1) *
        (1 + twoMomenta 0 * twoMomenta 1 - 2 * twoMomenta 0) = 0 := by
  simpa using bethe_scattering_contact_relation twoMomenta (Equiv.refl (Fin 2)) 0 1 (by decide)
