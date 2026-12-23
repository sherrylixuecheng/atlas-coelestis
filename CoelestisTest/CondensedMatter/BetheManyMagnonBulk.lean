import Coelestis.CondensedMatter.BetheManyMagnonBulk

/-!
Tests for the CD-04 draft `BetheManyMagnonBulk`: two magnons with the
distinct nonzero rapidities z = (2, 3), unit amplitudes and the
coordinates x = (0, 5).
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CondensedMatter

private noncomputable def zEx : Fin 2 → ℂ := ![2, 3]

private def xEx : Fin 2 → ℤ := ![0, 5]

private def cEx : Equiv.Perm (Fin 2) → ℂ := fun _ => 1

private lemma zEx_ne : ∀ i, zEx i ≠ 0 := by
  intro i
  fin_cases i <;> norm_num [zEx]

/-- Dispersion sum (2 + 1/2 - 2) + (3 + 1/3 - 2) = 11/6. -/
private lemma zEx_dispersion : (∑ j : Fin 2, (zEx j + (zEx j)⁻¹ - 2)) = 11 / 6 := by
  norm_num [zEx, Fin.sum_univ_two]

/-- Known answer: the identity monomial is 2⁰ · 3⁵ = 243. -/
example : betheBulkMonomial zEx 1 xEx = 243 := by
  norm_num [betheBulkMonomial, zEx, xEx, Fin.prod_univ_two]

/-- Known answer: the exchanged monomial is 3⁰ · 2⁵ = 32. -/
example : betheBulkMonomial zEx (Equiv.swap 0 1) xEx = 32 := by
  norm_num [betheBulkMonomial, zEx, xEx, Fin.prod_univ_two]

/-- Shift by `d = 2` in the second coordinate multiplies the identity monomial by 3². -/
example : betheBulkMonomial zEx 1 (Function.update xEx 1 (xEx 1 + 2)) =
    betheBulkMonomial zEx 1 xEx * 9 := by
  rw [bethe_bulk_monomial_shift zEx zEx_ne]
  norm_num [zEx]

/-- Non-vacuity of `bethe_many_magnon_bulk` with every hypothesis discharged and the
eigenvalue evaluated: the bulk operator acts on this wave as multiplication by 11/6. -/
example :
    (∑ j : Fin 2, (betheBulkWave zEx cEx (Function.update xEx j (xEx j + 1)) +
       betheBulkWave zEx cEx (Function.update xEx j (xEx j + -1)) -
       2 * betheBulkWave zEx cEx xEx)) =
    (11 / 6 : ℂ) * betheBulkWave zEx cEx xEx := by
  rw [bethe_many_magnon_bulk zEx zEx_ne cEx xEx, zEx_dispersion]

end Coelestis.CondensedMatter
