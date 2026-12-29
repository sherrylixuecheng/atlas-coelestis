import Coelestis.Electromagnetism.KirchhoffCauchyProblem

/-!
# Tests for EL-16 · Kirchhoff's formula solves the Cauchy problem

1. **Known answer**: with zero initial displacement the Kirchhoff solution is the sine
   propagator itself, `u(t) = S_c(t) b`, directly from the definition.
2. **Known answer**: zero data give the zero solution through the bridge to the Klein–Gordon
   evolution, `evolveU 0 τ 0 0 = 0`.
3. **The hypotheses hold together**: for `c = 2` and arbitrary Schwartz data the Cauchy theorem
   applies; its velocity clause gives `∂ₜu(0) = b` at the origin.
-/

set_option autoImplicit false

open scoped SchwartzMap Laplacian
open WaveEquation.Kirchhoff

namespace Coelestis.Electromagnetism.KirchhoffCauchyProblemTest

open Coelestis.Electromagnetism

/-- Test 1: zero displacement leaves only the sine propagator. -/
example (c t : ℝ) (b : Space 3 → ℂ) (x : Space 3) :
    waveEvolution c 0 b t x = wavePropagator c t b x := by
  simp [waveEvolution, wavePropagator, sphericalIntegral]

/-- Test 2: zero data evolve to zero (bridge to the Klein–Gordon evolution). -/
example (t : ℝ) (x : Space 3) :
    waveEvolution 1 (0 : 𝓢(Space 3, ℂ)) (0 : 𝓢(Space 3, ℂ)) t x = 0 := by
  rw [waveEvolution_eq_evolveU one_pos]
  simp [KleinGordon.evolveU]

/-- Test 3: the Cauchy theorem at `c = 2`; initial velocity at the origin. -/
example (a b : 𝓢(Space 3, ℂ)) :
    HasDerivAt (fun t => waveEvolution 2 a b t 0) (b 0) 0 :=
  (kirchhoff_cauchy_problem (by norm_num : (0 : ℝ) < 2) a b).2.1 0

end Coelestis.Electromagnetism.KirchhoffCauchyProblemTest
