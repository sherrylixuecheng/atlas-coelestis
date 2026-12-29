import CoelestisStatements.CondensedMatter.BetheTwoMagnonExplicitRing

/-! Check an actual adjacent-spin coefficient at length four and the
nonzero eigenvector at length seven. -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

private def adjacentDown : Fin 4 → Bool := fun i => decide (i = 0 ∨ i = 1)

example : betheTwoMagnonCubicState 4 adjacentDown = ⟨0, -2 * Real.sqrt 3⟩ := by
  have hMono : StrictMono (![0, 1] : Fin 2 → ℤ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  unfold betheTwoMagnonCubicState
  rw [xxx_sector_state_chart _ _ ![0, 1] hMono (fun k => by fin_cases k <;> simp)
    (fun k => by fin_cases k <;> simp) (fun i => by fin_cases i <;> simp [adjacentDown])]
  have hPerms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hPairs : betheOrderedPairs 2 = {(0, 1)} := by decide
  simp only [betheBulkWave, betheBulkMonomial, betheScatteringAmplitude, hPairs, hPerms]
  rw [Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, bethePairNumerator, betheTwoMagnonCubicRoots]
  have hCube : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  apply Complex.ext
  · simp [Complex.sub_re, Complex.mul_re, Complex.mul_im] <;> ring
  · simp [Complex.sub_im, Complex.mul_im, Complex.mul_re]
    nlinarith only [hCube]

example : betheTwoMagnonCubicState 7 ≠ 0 ∧ ∀ s : Fin 7 → Bool,
    xxxPeriodicExchange (finRotate 7) 1 (betheTwoMagnonCubicState 7) s =
      (-3 : ℂ) * betheTwoMagnonCubicState 7 s := by
  simpa using bethe_two_magnon_cubic_ring_eigenvector 7 (by decide) (by decide) 1

end Coelestis.CondensedMatter
