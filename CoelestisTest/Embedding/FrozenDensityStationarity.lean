import Coelestis.Embedding.FrozenDensityStationarity

/-! EM-14 tests: directional stationarity for explicit energy profiles along a variation.

Take total energy `E(s) = s² + 2s`, external contribution `V(s) = -2s` and active energy
`A(s) = 3s`. Then `E + V = s²` has a local minimum at `s = 0`, with slopes `E' = 2`,
`V' = -2` and `A' = 3`; the nonadditive slope is `E' - A' = -1`. -/

set_option autoImplicit false

namespace Coelestis.Embedding

-- A stationary quadratic total energy and zero external field.
example : IsLocalMin (fun s : ℝ => s ^ 2 + 0) 0 := by
  exact Filter.Eventually.of_forall (fun x => by simpa using sq_nonneg x)

example (a : ℝ) : a + (0 - a) + 0 = 0 := by ring

private def totalE (s : ℝ) : ℝ := s ^ 2 + 2 * s
private def activeE (s : ℝ) : ℝ := 3 * s
private def externalE (s : ℝ) : ℝ := -2 * s

private lemma totalE_deriv : HasDerivAt totalE 2 0 :=
  ((hasDerivAt_pow 2 (0 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)).congr_deriv
    (by norm_num)

private lemma activeE_deriv : HasDerivAt activeE 3 0 :=
  ((hasDerivAt_id (0 : ℝ)).const_mul 3).congr_deriv (by norm_num)

private lemma externalE_deriv : HasDerivAt externalE (-2) 0 :=
  ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).congr_deriv (by norm_num)

private lemma total_external_localMin : IsLocalMin (fun s => totalE s + externalE s) 0 :=
  Filter.Eventually.of_forall fun x => by
    simp only [totalE, externalE]
    nlinarith [sq_nonneg x]

/-- Known answer: the stationary combination is `E + V = s²`. -/
example (x : ℝ) : totalE x + externalE x = x ^ 2 := by
  simp only [totalE, externalE]
  ring

/-- Non-vacuity witness: every hypothesis of `frozen_directional_stationarity` is discharged,
and the slope balance reads `3 + (2 - 3) + (-2) = 0`. -/
example : (3 : ℝ) + (2 - 3) + -2 = 0 :=
  frozen_directional_stationarity totalE activeE externalE 1 0 2 3 (-2) totalE_deriv
    activeE_deriv externalE_deriv total_external_localMin

end Coelestis.Embedding
