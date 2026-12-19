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
  have hcomp := ho.comp t hArrival
  have hη : (η ∘ arrival) = fun s => η s + χ := funext hTravel
  rw [hη] at hcomp
  have hrate := hcomp.unique (he.add_const χ)
  have hao : ao ≠ 0 := by
    intro h
    simp [h] at hrate
    exact hae.ne' hrate.symm
  field_simp [hao, hae.ne'] at hrate ⊢
  nlinarith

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
  have hzpos : 0 < 1 + z := hz.symm ▸ div_pos hao hae
  have hx : (1 + z) * (ae * S) = ao * S := by
    rw [hz]
    field_simp
  have hτz : τ = 1 + z := hτ.trans hz.symm
  have hden : dL ^ 2 = ((1 + z) ^ 2 * dA) ^ 2 := by
    have hf : (rate * energy) / (((1 + z) ^ 2 * dA) ^ 2) =
        (rate * energy) / dL ^ 2 := by
      rw [← hflux, hτz, hdA, ← hx]
      field_simp [hzpos.ne', hae.ne', hS.ne']
    have htarget : 0 < (1 + z) ^ 2 * dA := by rw [hdA]; positivity
    exact mul_left_cancel₀ (mul_ne_zero hrate.ne' henergy.ne')
      ((div_eq_div_iff (pow_ne_zero _ htarget.ne') (pow_ne_zero _ hdL.ne')).mp hf)
  have htarget : 0 < (1 + z) ^ 2 * dA := by rw [hdA]; positivity
  nlinarith [mul_pos hdL htarget]

end Coelestis.Astrophysics
