import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Bethe's nonrelativistic Lamb-shift estimate (AM-17)

Bethe (Phys. Rev. 72, 339–341, 1947), equations (5), (6), (11), and (12).
Take the mass-subtracted dipole self-energy kernel as input. For a positive excitation
gap, integrate it up to a positive photon-energy cutoff and bound the error in dropping
the gap from the numerator of the logarithm. For a finite positive-gap channel model,
replace the leading logarithms by one weighted geometric mean and use the Coulomb
S-state sum rule as an explicit hypothesis. The final numerical check takes Bethe's
rounded hydrogen 2s inputs and neglects the 2p shift as in his estimate.

The positive-gap integral excludes negative-gap channels and their principal values.
The full hydrogen spectrum and sum rule, the effective excitation energy, and the
relativistic cutoff are physical inputs. Relativistic self-energy, recoil, and vacuum
polarization are outside this model.
-/

open scoped BigOperators Interval

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Integral of the positive-gap mass-subtracted kernel at a finite cutoff. -/
theorem bethe_cutoff_integral {gap cutoff : ℝ} (hGap : 0 < gap) (hCutoff : 0 ≤ cutoff) :
    (∫ k in (0 : ℝ)..cutoff, gap / (gap + k)) =
      gap * Real.log ((cutoff + gap) / gap) := by
  sorry

/-- Dropping the gap from the cutoff numerator gives a one-sided error of at most gap²/cutoff. -/
theorem bethe_cutoff_leading_log_error {gap cutoff : ℝ}
    (hGap : 0 < gap) (hCutoff : 0 < cutoff) :
    let error := (∫ k in (0 : ℝ)..cutoff, gap / (gap + k)) -
      gap * Real.log (cutoff / gap)
    0 ≤ error ∧ error ≤ gap ^ 2 / cutoff := by
  sorry

/-- In a finite channel model the leading logs combine into one log of the effective gap.
The weights represent the excitation gaps times squared dipole velocity matrix elements
in units of c². The Coulomb S-state weighted sum is supplied as a hypothesis. -/
theorem bethe_s_state_leading_log {ι : Type*} [Fintype ι]
    (gap weight : ι → ℝ) (cutoff alpha Z rydberg n : ℝ)
    (hGap : ∀ i, 0 < gap i) (hCutoff : 0 < cutoff)
    (hWeight : 0 < ∑ i, weight i)
    (hSum : ∑ i, weight i = 4 * alpha ^ 2 * Z ^ 4 * rydberg / n ^ 3) :
    let effectiveGap := Real.exp ((∑ i, weight i * Real.log (gap i)) / (∑ i, weight i))
    2 * alpha / (3 * Real.pi) * (∑ i, weight i * Real.log (cutoff / gap i)) =
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / n ^ 3 *
        Real.log (cutoff / effectiveGap) := by
  sorry

/-- The leading-log hydrogen estimate in MHz, using a cutoff of 511000 eV, an effective
excitation energy of 17.8 times 13.6 eV, and Bethe's rounded prefactor of 136 MHz. -/
theorem bethe_hydrogen_estimate_mhz :
    let estimate : ℝ := 136 * Real.log (511000 / (17.8 * 13.6))
    1035 < estimate ∧ estimate < 1050 := by
  sorry

end Coelestis.AMOPhysics
