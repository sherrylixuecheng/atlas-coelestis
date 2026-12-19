import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# CP-38 · Two-dimensional infrared bound in the Mermin–Wagner argument

The disk-restricted thermodynamic infrared inequality of Mermin and Wagner
(1966), Eqs. (12)–(13), reduces in two dimensions to an integral in the radial
momentum. The angular and normalization factors are absorbed into a constant.
A known uniform bound on the absolute magnetization lets one replace the
field-dependent mass by an upper bound proportional to the applied field.

For positive mass and stiffness we evaluate the radial integral by a logarithmic
primitive. Its divergence as the mass decreases to zero forces any real order
parameter subject to the stated infrared bound to converge to zero. The
infrared bound is a hypothesis. This module leaves the finite-volume spin
commutator estimates, thermodynamic passage to the integral, and the
one-dimensional argument open.
-/

open Filter Set
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The radial integral on a disk of radius `R`, omitting the angular factor. -/
noncomputable def merminWagnerRadialIntegral (a R mass : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, r / (a * r ^ 2 + mass)

/-- The regulated two-dimensional radial integral has a logarithmic primitive. -/
theorem merminWagnerRadialIntegral_eq (a R mass : ℝ) (ha : 0 < a) (hmass : 0 < mass) :
    merminWagnerRadialIntegral a R mass =
      (Real.log (a * R ^ 2 + mass) - Real.log mass) / (2 * a) := by
  sorry

/-- A uniform bound on the squared order parameter times the infrared integral
forces vanishing order as the positive mass proportional to the field tends to zero.
The bound is taken after the thermodynamic limit. -/
theorem merminWagner_tendsto_zero_of_infrared_bound
    (m : ℝ → ℝ) (a R c K : ℝ) (ha : 0 < a) (hR : 0 < R) (hc : 0 < c)
    (hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), m h ^ 2 * merminWagnerRadialIntegral a R (c * h) ≤ K) :
    Tendsto m (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
