import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
# The first-order FLRW redshift–distance law (AC-21)

At a fixed observation time inside the model interval, compare cosmological redshift
with today's proper distance to the emitter, equal to the observation-time scale factor
times the line-of-sight comoving distance. Both functions vanish at coincident emission
and observation times. Dividing their slope limits yields the ratio H₀/c, including the
case H₀ = 0. This uses the prescribed FLRW redshift and comoving distance definitions.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Set Cosmology Cosmology.FLRW.FriedmannEquation
open scoped Topology Time

/-- For nearby emission times, z divided by present-epoch proper distance tends to H₀/c. -/
theorem flrw_redshift_div_present_distance_tendsto (U : FLRW) (c : SpeedOfLight)
    (t₀ : Time) (ht₀ : t₀ ∈ U.I) :
    Tendsto (fun τ : ℝ =>
      U.redshift t₀ ⟨τ⟩ / U.properDistance (U.comovingDistance c ⟨τ⟩ t₀) t₀)
      (𝓝[≠] t₀.val) (𝓝 (hubbleConstant U.a t₀ / (c : ℝ))) := by
  sorry

end Coelestis.Astrophysics
