import CoelestisStatements.AMOPhysics.BetheSumRuleExcited

/-!
# Bethe's signed channel principal value and finite-cutoff error (AM-17)

In the finite nonrelativistic dipole model, integrate the supplied mass-subtracted
kernel over photon energies between zero and the cutoff, deleting a symmetric
open interval of radius `exclusion` around an interior pole for a negative gap.
Excitation gaps are nonzero. A cutoff at least twice every gap magnitude keeps
the pole away from the endpoint and controls the error of the leading logarithm.

The two logarithms of the exclusion radius cancel exactly in the negative-gap
channel. The bounds on the logarithm then give a one-sided error for any finite
set of signed gaps with nonnegative transition strengths. The signed weight sum
is supplied for the assembly with the effective-gap formula. The kernel,
continuum spectrum, Coulomb contact value and hydrogen 2s effective gap are
physical inputs to the larger calculation.

Catalogue parent: AM-17. Written by GPT-6.2 Sol medium.
-/

open scoped BigOperators Interval
open Filter Set

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Positive gaps use the ordinary integral. Negative gaps use two integrals with a
symmetric neighborhood of the pole at `-gap` excluded. -/
noncomputable def betheSignedCutoffChannel (gap cutoff exclusion : ℝ) : ℝ :=
  if 0 < gap then
    ∫ k in (0 : ℝ)..cutoff, gap / (gap + k)
  else
    (∫ k in (0 : ℝ)..(-gap - exclusion), gap / (gap + k)) +
      ∫ k in (-gap + exclusion)..cutoff, gap / (gap + k)

/-- The signed channel integral equals the finite-cutoff logarithm as soon as the
deleted interval fits inside the integration range for a negative gap. -/
theorem bethe_signed_cutoff_channel_exact {gap cutoff exclusion : ℝ}
    (hGap : gap ≠ 0) (hCutoff : 0 < cutoff) (hEnd : 0 < cutoff + gap)
    (hExclusion : 0 < exclusion)
    (hInterior : gap < 0 → exclusion < -gap ∧ exclusion < cutoff + gap) :
    betheSignedCutoffChannel gap cutoff exclusion = gap * Real.log ((cutoff + gap) / |gap|) := by
  sorry

/-- The Cauchy principal value comes from a constant deleted-neighborhood
integral for all sufficiently small positive radii. -/
theorem bethe_signed_cutoff_principal_value {gap cutoff : ℝ}
    (hGap : gap ≠ 0) (hCutoff : 0 < cutoff) (hEnd : 0 < cutoff + gap) :
    Tendsto (betheSignedCutoffChannel gap cutoff) (nhdsWithin 0 (Ioi 0))
      (nhds (gap * Real.log ((cutoff + gap) / |gap|))) := by
  sorry

/-- With a cutoff at least twice the absolute gap, replacing the finite-cutoff
channel by its leading logarithm underestimates it by at most `2 * gap ^ 2 / cutoff`. -/
theorem bethe_signed_cutoff_channel_error {gap cutoff exclusion : ℝ}
    (hGap : gap ≠ 0) (hCutoff : 0 < cutoff) (hScale : 2 * |gap| ≤ cutoff)
    (hExclusion : 0 < exclusion)
    (hInterior : gap < 0 → exclusion < -gap ∧ exclusion < cutoff + gap) :
    let error := betheSignedCutoffChannel gap cutoff exclusion -
      gap * Real.log (cutoff / |gap|)
    0 ≤ error ∧ error ≤ 2 * gap ^ 2 / cutoff := by
  sorry

/-- Summing the channel errors and collapsing the leading logarithms gives an
explicit bound on the signed finite-cutoff Bethe shift in the finite channel model. -/
theorem bethe_signed_cutoff_effective_gap_error {ι : Type*} [Fintype ι]
    (gap strength : ι → ℝ) (cutoff exclusion alpha Z rydberg n : ℝ)
    (hGap : ∀ i, gap i ≠ 0) (hStrength : ∀ i, 0 ≤ strength i) (hCutoff : 0 < cutoff)
    (hScale : ∀ i, 2 * |gap i| ≤ cutoff) (hExclusion : 0 < exclusion)
    (hInterior : ∀ i, gap i < 0 → exclusion < -gap i ∧ exclusion < cutoff + gap i)
    (hAlpha : 0 ≤ alpha)
    (hWeight : (∑ i, gap i * strength i) ≠ 0)
    (hSum : (∑ i, gap i * strength i) = 4 * alpha ^ 2 * Z ^ 4 * rydberg / n ^ 3) :
    let effectiveGap := Real.exp
      ((∑ i, (gap i * strength i) * Real.log |gap i|) / (∑ i, gap i * strength i))
    let error := 2 * alpha / (3 * Real.pi) *
        (∑ i, strength i * betheSignedCutoffChannel (gap i) cutoff exclusion) -
      (8 / (3 * Real.pi)) * alpha ^ 3 * Z ^ 4 * rydberg / n ^ 3 *
        Real.log (cutoff / effectiveGap)
    0 ≤ error ∧ error ≤ 2 * alpha / (3 * Real.pi) *
      (∑ i, strength i * (2 * (gap i) ^ 2 / cutoff)) := by
  sorry

end Coelestis.AMOPhysics
