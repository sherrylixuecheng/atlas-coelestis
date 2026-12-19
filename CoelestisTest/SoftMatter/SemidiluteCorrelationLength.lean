import Coelestis.SoftMatter.SemidiluteCorrelationLength

/-!
# Tests for the semidilute correlation length

1. **Non-vacuity**: `A = 1`, `a = 1`, `c = 1`, `ν = 3/5` (`3ν ≠ 1`) satisfy the hypotheses.
2. **Known answers**: `R_g(1) = 1`, `c*(1) = 1`; with `a = c = 1` and the Flory exponent,
   `ξ = 1 · 1^{−3/4} = 1` for every `N ≥ 1`; with the wrong exponent `m = 0` the correlation
   length `R_g = N^{3/5}` depends on `N`.
-/

namespace Coelestis.SoftMatter.Test

open Coelestis.SoftMatter

example : gyrationRadius 1 (3 / 5) 1 = 1 ∧ overlapConcentration 1 (3 / 5) 1 = 1 := by
  norm_num [gyrationRadius, overlapConcentration]

example (N : ℕ) (hN : 1 ≤ N) : correlationLength 1 1 (3 / 5) (-3 / 4) 1 N = 1 := by
  rw [(correlationLength_flory (by norm_num) (by norm_num) hN).2]; norm_num

example : ∀ N : ℕ, 1 ≤ N →
    correlationLength 1 1 (3 / 5) (-(3 / 5) / (3 * (3 / 5) - 1)) 1 N =
      correlationLength 1 1 (3 / 5) (-(3 / 5) / (3 * (3 / 5) - 1)) 1 1 :=
  (correlationLength_indep_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr rfl

example : ¬ ∀ N : ℕ, 1 ≤ N →
    correlationLength 1 1 (3 / 5) 0 1 N = correlationLength 1 1 (3 / 5) 0 1 1 := by
  rw [correlationLength_indep_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : correlationLength 1 1 (3 / 5) 0 (overlapConcentration 1 (3 / 5) 2) 2 =
    gyrationRadius 1 (3 / 5) 2 :=
  (correlationLength_overlap_iff (by norm_num) (by norm_num)).mpr rfl

end Coelestis.SoftMatter.Test
