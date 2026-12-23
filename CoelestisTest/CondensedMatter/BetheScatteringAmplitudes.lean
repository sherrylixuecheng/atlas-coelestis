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

namespace BSTest
open Coelestis.CondensedMatter

-- Three magnons z = (2, 3, 5): ordered numerators 1 + ab - 2a are 3, 7, 10, so A(id) = 210.
example : betheScatteringAmplitude ![(2 : ℂ), 3, 5] (Equiv.refl (Fin 3)) = 210 := by
  have hp : betheOrderedPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  rw [betheScatteringAmplitude, hp]
  simp [bethePairNumerator]
  norm_num

example :
    betheScatteringAmplitude ![(2 : ℂ), 3, 5] (Equiv.refl (Fin 3)) * (1 + 3 * 5 - 2 * 5) +
      betheScatteringAmplitude ![(2 : ℂ), 3, 5] (Equiv.swap 1 2) * (1 + 3 * 5 - 2 * 3) = 0 := by
  simpa using bethe_scattering_contact_relation ![(2 : ℂ), 3, 5] (Equiv.refl (Fin 3)) 1 2
    (by decide)

end BSTest
