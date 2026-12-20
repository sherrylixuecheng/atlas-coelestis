import Coelestis.CondensedMatter.BetheTwoMagnonNonvanishing

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example :
    xxxSectorState (L := 4)
      (betheBulkWave ![1, -1] (betheScatteringAmplitude ![1, -1])) ≠ 0 :=
  bethe_two_magnon_state_ne_zero (by decide) ![1, -1] (by norm_num)

example :
    betheBulkWave ![1, -1] (betheScatteringAmplitude ![1, -1]) ![0, 1] = 0 ∧
      betheBulkWave ![1, -1] (betheScatteringAmplitude ![1, -1]) ![0, 2] = -4 := by
  have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hPairs : betheOrderedPairs 2 = {(0, 1)} := by decide
  constructor <;>
    simp only [betheBulkWave, betheBulkMonomial, betheScatteringAmplitude, hPairs, hPerm] <;>
    rw [Finset.sum_pair (by decide)] <;>
    norm_num [Fin.prod_univ_two, bethePairNumerator]

end Coelestis.CondensedMatter
