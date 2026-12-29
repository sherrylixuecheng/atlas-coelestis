import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.ClosedForm.MasslessSpace
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.FreeEvolution

/-!
# EL-16 · Kirchhoff's formula solves the Cauchy problem for the 3D wave equation

**Theory.** Kirchhoff's formula: for initial displacement `a` and initial velocity `b` on
`ℝ³`, the function `u(t) = ∂ₜ S_c(t) a + S_c(t) b`, with the spherical-mean propagator
`S_c(t) f (x) = (t / 4π) ∫_{S²} f(x + c t n) dσ(n)`, solves `∂ₜ²u = c² Δu`, `u(0) = a`,
`∂ₜu(0) = b`.

**Version.** Three space dimensions, wave speed `c > 0`, complex-valued Schwartz data `a`, `b`,
every real time `t` (both signs), classical pointwise time derivatives and the classical
Laplacian of the spatial slice `u t`. The solution is Physlib's `waveEvolution` (the
Kirchhoff formula with Lean's `deriv` for `∂ₜ`), not a new definition.

**Setting and assumptions.** `Space 3` from Physlib; `c > 0`; `a b : 𝓢(Space 3, ℂ)`.

**Results.**
* `waveEvolution_eq_evolveU`: the Kirchhoff solution equals Physlib's Fourier-multiplier
  Klein–Gordon evolution at mass `0`, evaluated at the rescaled time `c t` with velocity
  datum `c⁻¹ b`: `u(t) = cos(c t ω) a + sin(c t ω)/ω (c⁻¹ b)`.
* `kirchhoff_cauchy_problem`: `u(0) = a`, `∂ₜu(0) = b` and, for every `t` and `x`,
  `∂ₜ(∂ₜu)(t, x) = c² Δ(u t)(x)` (the time derivative of `deriv (u · x)` exists and equals
  `c² Δ (u t) x`).

**Proof sketch.** Scaling, `S_c(t) = c⁻¹ S_1(c t)`. Physlib's `sineEvolution_zero_mass_three`
identifies `S_1(t)` with the massless sine evolution on Schwartz functions; its time derivative
is the cosine evolution (`hasDerivAt_sineEvolution_apply`), so `u(t) = evolveU 0 (c t) a (c⁻¹ b)`.
Then `hasDerivAt_evolveU`, `hasDerivAt_evolveV` give the first and second time derivatives,
`frequencySqOperator_eq` identifies `ω²` with `-Δ` at mass `0`, and `cosEvolution_zero`,
`sineEvolution_zero` give the initial data.

**Not covered.** Uniqueness of the Cauchy problem; data that are only `C²`/`C³` rather than
Schwartz; the inhomogeneous problem (EL-08 covers the retarded part); the failure of Huygens'
principle in even dimensions.

Catalogue id EL-16 (proposed EL-16.5, EL-16.6).
-/

set_option autoImplicit false

open scoped SchwartzMap Laplacian
open WaveEquation.Kirchhoff

namespace Coelestis.Electromagnetism

/-- Kirchhoff's solution is the massless Klein–Gordon evolution at the rescaled time `c t`
with velocity datum `c⁻¹ b`. -/
theorem waveEvolution_eq_evolveU {c : ℝ} (hc : 0 < c) (a b : 𝓢(Space 3, ℂ)) (t : ℝ)
    (x : Space 3) :
    waveEvolution c a b t x = KleinGordon.evolveU 0 (c * t) a ((c : ℂ)⁻¹ • b) x := by
  sorry

/-- **Kirchhoff's formula solves the Cauchy problem.** For `c > 0` and Schwartz data `a`, `b`,
`u = waveEvolution c a b` has `u(0) = a`, `∂ₜu(0) = b`, and `∂ₜ²u = c² Δu` at every time and
point. -/
theorem kirchhoff_cauchy_problem {c : ℝ} (hc : 0 < c) (a b : 𝓢(Space 3, ℂ)) :
    (∀ x, waveEvolution c a b 0 x = a x) ∧
      (∀ x, HasDerivAt (fun t => waveEvolution c a b t x) (b x) 0) ∧
      ∀ t x, HasDerivAt (fun τ => deriv (fun s => waveEvolution c a b s x) τ)
        ((c : ℂ) ^ 2 * Δ (waveEvolution c a b t) x) t := by
  sorry

end Coelestis.Electromagnetism
