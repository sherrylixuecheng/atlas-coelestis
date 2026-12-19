import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# AC-17 · Photon arrival dilation and distance duality in FLRW

For a radial null ray between fixed comoving endpoints the conformal-time
difference is constant. Differentiating this condition, with η′ = 1/a, gives
arrival-time dilation aₒ/aₑ. For the distance step, supply the FLRW area radii
aₒ Sₖ(χ) at reception and d_A = aₑ Sₖ(χ) at emission. With conserved photon
number, the arrival rate falls by the time dilation and each photon energy falls
by 1 + z. Equating the resulting flux to the luminosity-distance flux gives
d_L = (1 + z)² d_A for positive distances. The conformal-time and area-radius
laws are geometric inputs; arbitrary-spacetime reciprocity is outside scope.
-/

namespace Coelestis.Astrophysics

/-- Fixed conformal travel time determines the derivative of the photon arrival
time with respect to emission time. -/
theorem flrw_arrival_time_dilation (η arrival : ℝ → ℝ)
    {t τ ae ao χ : ℝ} (hae : 0 < ae)
    (he : HasDerivAt η ae⁻¹ t) (ho : HasDerivAt η ao⁻¹ (arrival t))
    (hArrival : HasDerivAt arrival τ t)
    (hTravel : ∀ s, η (arrival s) = η s + χ) :
    τ = ao / ae := by
  sorry

/-- In FLRW, the common comoving area radius and the two redshift factors in
the received photon power imply luminosity–angular distance duality. Flux here
is bolometric flux multiplied by 4π, canceling the common solid-angle factor. -/
theorem flrw_distance_duality_of_photon_transport
    {ae ao S z τ rate energy dA dL : ℝ}
    (hae : 0 < ae) (hao : 0 < ao) (hS : 0 < S)
    (hrate : 0 < rate) (henergy : 0 < energy) (hdL : 0 < dL)
    (hz : 1 + z = ao / ae) (hτ : τ = ao / ae) (hdA : dA = ae * S)
    (hflux : (rate / τ) * (energy / (1 + z)) / (ao * S) ^ 2 =
      (rate * energy) / dL ^ 2) :
    dL = (1 + z) ^ 2 * dA := by
  sorry

end Coelestis.Astrophysics
