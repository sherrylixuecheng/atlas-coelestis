import CoelestisStatements.Plasma.PenroseContinuousResponse

/-!
# PL-13 · Penrose threshold for the even single-sign-change quotient

For even equilibrium data write g(v)=f₀′(v)/v. The symmetric
susceptibility is the integral of g(v) v²/(v²-z²). The sign assumption
is g(v)(v²-c²) ≤ 0 for some c ≥ 0. An off-axis complex root with a
positive real susceptibility is impossible: subtract a multiple of the
imaginary integrand from the real integrand to leave the given sign.
On the imaginary axis, comparison of the response weight with its
value at c makes the threshold necessary. The existing continuous-axis
argument proves sufficiency. The kinetic derivation of the dispersion
relation and equilibria outside this sign class are separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter

/-- Susceptibility after pairing the velocities of an even equilibrium. -/
noncomputable def penroseSymmetricResponse (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ v : ℝ, (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2))

private theorem penrose_denominator_nonzero (z : ℂ) (hz : 0 < z.im) (v : ℝ) :
    (v : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  sorry

private theorem penrose_symmetric_integrable (g : ℝ → ℝ) (hg : Integrable g)
    (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun v : ℝ => (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2))) := by
  sorry

/-- On the upper imaginary axis the complex susceptibility is real. -/
theorem penrose_symmetric_response_on_axis (g : ℝ → ℝ) (s : ℝ) (hs : 0 < s) :
    penroseSymmetricResponse g (Complex.I * (s : ℂ)) =
      (penroseImaginaryResponse g s : ℂ) := by
  sorry

/-- For an even-profile derivative quotient of one sign change, a growing
dispersion root exists exactly above the zero-speed threshold. -/
theorem penrose_single_sign_change_criterion (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃ z : ℂ, 0 < z.im ∧ penroseSymmetricResponse g z = (k : ℂ) ^ 2) ↔
      k ^ 2 < ∫ v, g v := by
  sorry

end Coelestis.Plasma
