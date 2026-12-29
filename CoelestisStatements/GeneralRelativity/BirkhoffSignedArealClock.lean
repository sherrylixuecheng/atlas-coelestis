import GravityInLean.Birkhoff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Birkhoff's theorem on a signed diagonal areal chart (GR-10 extension)

The supplied open time and radius intervals contain a reference point. The metric is
`-A(t,r) dt² + B(t,r) dr² + r² dΩ²`, with twice continuously differentiable nonzero coefficients.
Away from the angular poles the angular entries are positive, and `A * B > 0` gives the
Lorentzian signature `(-+++)`. Both the exterior and the interior signs are allowed.
This is a diagonal areal-chart result, with the initial chart supplied as a hypothesis.

The GravityInLean vacuum characterization gives `B = f⁻¹` and `A = k(t) f`, where
`f = 1 - 2 M / r`. The product `A * B` gives a positive `k` in either sign sector.
Integrating `√k` gives the coordinate relabelling, with radius and angles fixed.
The diagonal chart omits the Schwarzschild horizon, as follows from the nonzero radial coefficient.
The integration argument follows `GravityInLean.birkhoff_resetClocks` for the exterior.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open GravityInLean Set

/-- A vacuum Lorentzian diagonal areal chart admits a strictly increasing Schwarzschild coordinate
relabeling of `t` on the whole time interval, including when the radial coordinate is timelike.
The equality holds on every tangent vector under the derivative of the relabelling. -/
theorem birkhoff_signed_areal_clock {A B : ℝ → ℝ → ℝ} {J I : Set ℝ} {t₀ r₀ : ℝ}
    (h : Setting A B J I) (ht₀ : t₀ ∈ J) (hr₀ : r₀ ∈ I)
    (hLorentz : ∀ t ∈ J, ∀ r ∈ I, 0 < A t r * B t r) (hVacuum : IsEmptyOn A B J I) :
    ∃ M : ℝ, ∃ T : ℝ → ℝ,
      T t₀ = 0 ∧ ContDiffOn ℝ 1 T J ∧ StrictMonoOn T J ∧
      (∀ t ∈ J, 0 < deriv T t) ∧ (∀ r ∈ I, r ≠ 2 * M) ∧
      ∀ x : Coords 4, x 0 ∈ J → x 1 ∈ I → ∀ v : Coords 4,
        stepLength (changingG A B) x v =
          stepLength (roundG (schwA M) (schwB M)) (resetTime T x)
            (fderiv ℝ (resetTime T) x v) := by
  sorry

end Coelestis.GeneralRelativity
