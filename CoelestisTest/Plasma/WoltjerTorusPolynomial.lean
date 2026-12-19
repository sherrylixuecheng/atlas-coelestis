import Coelestis.Plasma.WoltjerTorusPolynomial

/-! # PL-12 · Transverse cosine wave on the unit torus -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Matrix

private def torusMode (_ : Unit) : Fin 3 → ℤ := ![0, 0, 1]
private def torusAmplitude (_ : Unit) : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![1, 0, 0], 0)

example :
    let k := fun n => woltjerWaveVector (torusMode n)
    let A := woltjerSynthesis k (fun n => woltjerModePotential (k n) (torusAmplitude n))
    (∀ x j, A (x + Pi.single j 1) = A x) ∧
      (∀ x, woltjerCurl A x = woltjerSynthesis k torusAmplitude x) ∧
      (∀ x, woltjerDivergence A x = 0) := by
  refine woltjer_torus_polynomial_potential torusMode torusAmplitude ?_ ?_ ?_
  · intro n
    norm_num [woltjerWaveVector, torusMode, vec3_dotProduct, Real.pi_ne_zero]
  · intro n
    norm_num [woltjerWaveVector, torusMode, torusAmplitude, vec3_dotProduct, Matrix.vecHead]
  · intro n
    simp [torusAmplitude]

example : woltjerSynthesis (fun n => woltjerWaveVector (torusMode n)) torusAmplitude 0 0 = 1 := by
  simp [woltjerSynthesis, torusAmplitude]

end CoelestisTest.Plasma
