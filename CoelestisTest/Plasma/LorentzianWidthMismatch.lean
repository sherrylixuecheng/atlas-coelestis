import Coelestis.Plasma.LorentzianWidthMismatch

/-!
# Distinct equilibrium and initial widths

At wave number and plasma frequency one, widths one and two give a
nonzero ballistic residue. The exact density at t = π has a positive
exp(−2π) term in addition to the negative oscillatory exp(−π) term.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.Elasticity

namespace Coelestis.Plasma

example :
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = pnLorentzianSlope 2 v) ∧
      (∫ v : ℝ, f Real.pi v) =
        (((Real.exp (-(2 * Real.pi)) - Real.exp (-Real.pi)) / 2 : ℝ) : ℂ) := by
  obtain ⟨f, hInit, _, hDensity⟩ :=
    lorentzian_kinetic_width_response 1 2 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨f, fun v => by simpa using hInit v, ?_⟩
  rw [hDensity Real.pi Real.pi_pos.le]
  norm_num [lorentzianWidthResponse, Real.cos_pi, Real.sin_pi, neg_mul, sub_eq_add_neg]

end Coelestis.Plasma
