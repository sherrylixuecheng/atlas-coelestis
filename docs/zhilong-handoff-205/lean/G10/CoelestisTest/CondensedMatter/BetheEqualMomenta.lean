import Coelestis.CondensedMatter.BetheEqualMomenta

/-!
# Tests for the Bethe nonvanishing criterion (CD-56)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.Test

/-- Known answer: a vanishing pair numerator at `a = 2`, `b = 3/2`. -/
example : bethePairNumerator 2 (3 / 2) = 0 := by
  norm_num [bethePairNumerator]

/-- The singular ordered pair `(2, 3/2)`, excluded by CD-89, still gives a nonzero state. -/
example : xxxSectorState (L := 4)
    (betheBulkWave ![2, 3 / 2] (betheScatteringAmplitude ![2, 3 / 2])) ≠ 0 := by
  refine (bethe_state_ne_zero_iff_injective (by norm_num) _ fun i => ?_).mpr ?_
  · fin_cases i <;> norm_num
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h ⊢

/-- Equal quasi-momenta give the zero state. -/
example : ¬ xxxSectorState (L := 5)
    (betheBulkWave (fun _ : Fin 2 => 2) (betheScatteringAmplitude fun _ : Fin 2 => 2)) ≠ 0 := by
  rw [bethe_two_magnon_state_ne_zero_iff (by norm_num)]
  simp

end Coelestis.CondensedMatter.Test
