import CoelestisStatements.Plasma.PenroseSingleSignChange

/-!
# PL-13 · Growing Vlasov–Poisson modes for an even single-sign-change quotient

The normalized one-dimensional electrostatic Fourier equations with field of
unit amplitude determine the velocity perturbation. For even integrable
g(v) with equilibrium derivative v g(v), the growing-mode velocity pole
lies off the real axis and the perturbation is integrable. Pairing reflected
velocities recovers the symmetric Penrose response. The existing root
criterion then gives necessity and sufficiency for growing normal modes in
this sign class. The equations here are in Fourier variables. General
equilibrium profiles and an initial-value stability theorem are separate.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter

/-- The velocity profile determined by the Fourier Vlasov equation at unit field. -/
noncomputable def penroseModeProfile (g : ℝ → ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  (g v : ℂ) * ((v : ℂ) / ((v : ℂ) - z))

private theorem penrose_mode_sub_ne (z : ℂ) (hz : 0 < z.im) (v : ℝ) :
    (v : ℂ) - z ≠ 0 := by
  sorry

private theorem penrose_mode_profile_integrable (g : ℝ → ℝ) (hg : Integrable g)
    (z : ℂ) (hz : 0 < z.im) : Integrable (penroseModeProfile g z) := by
  sorry

/-- Reflection identifies the integral of the actual velocity profile with the symmetric response. -/
theorem penrose_mode_profile_integral (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (z : ℂ) (hz : 0 < z.im) :
    (∫ v, penroseModeProfile g z v) = penroseSymmetricResponse g z := by
  sorry

/-- A normalized growing Fourier mode exists exactly below the threshold in wavenumber squared. -/
theorem penrose_normalized_mode_threshold (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (c : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ v : ℝ, ((v : ℂ) - z) * f v = (g v : ℂ) * (v : ℂ)) ∧
      (∫ v, f v) = (k : ℂ) ^ 2) ↔ k ^ 2 < ∫ v, g v := by
  sorry

end Coelestis.Plasma
