import Coelestis.CondensedMatter.BetheSeparatedNonvanishing

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Two distinct nonzero quasi-momenta meet the stated regularity condition
on a four-site ring. The test does not impose the winding equations. -/
example : xxxSectorState (L := 4)
    (betheBulkWave (![2, 3] : Fin 2 → ℂ) (betheScatteringAmplitude ![2, 3])) ≠ 0 := by
  apply bethe_separated_state_ne_zero (by decide)
  · intro i
    fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [bethePairNumerator] at *

example : bethePairNumerator (2 : ℂ) 3 = 3 := by
  norm_num [bethePairNumerator]

end Coelestis.CondensedMatter
