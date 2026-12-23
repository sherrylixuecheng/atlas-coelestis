import CoelestisShared.StarkSummability
import Coelestis.SolidElectronic.WannierStark

/-!
# BS-43 · Absolute and square summability of the actual Bessel ladder (part of BS-17)

Use Mathlib's regularized hypergeometric series for Jₙ. Bounding
(n+k)! below by n! leaves two convergent exponential series. The negative
orders follow by reflection, and translation gives both columns
of the tight-binding ladder matrix. No orthogonality or completeness
is inferred from this estimate.
-/

set_option autoImplicit false
open Complex
namespace Coelestis.SolidElectronic

/-- Uniform majorant in the nonnegative integer order. -/
theorem stark_bessel_majorant (z : ℂ) (n : ℕ) :
    ‖besselJ (n : ℂ) z‖ ≤ (‖z / 2‖ ^ n / (n.factorial : ℝ)) *
      ∑' k : ℕ, ‖-((z / 2) ^ 2)‖ ^ k / (k.factorial : ℝ) :=
  CoelestisShared.StarkSummability.besselMajorant z n

/-- Both tails of the integer-order Bessel family are absolutely summable. -/
theorem stark_bessel_summable (z : ℂ) :
    Summable (fun m : ℤ => ‖besselJ (m : ℂ) z‖) :=
  CoelestisShared.StarkSummability.besselSummable z

/-- Each tight-binding eigenstate is a genuine square-summable sequence. -/
theorem stark_state_summable_sq (t Δ : ℝ) (n : ℤ) :
    Summable (fun m : ℤ => ‖starkState t Δ n m‖ ^ 2) :=
  CoelestisShared.StarkSummability.translatedBesselSummableSq (2 * (t : ℂ) / (Δ : ℂ)) n

end Coelestis.SolidElectronic
