import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
The last section derives η′ = 1/a, the travel identity and hence the time dilation
from the integrated radial null condition for a continuous positive scale factor.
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

/-!
## Time dilation and distance duality from the radial null ray

For a continuous, everywhere positive scale factor `a` the conformal time is
`η(t) = ∫₀ᵗ ds / a(s)` (`flrwConformalTime`). A radial null ray emitted at time `s` from a source
at fixed comoving distance `χ` is received at `arrival s`; the FLRW radial null condition
`dχ = dt / a` in integrated form reads `∫_s^{arrival s} du / a(u) = χ` (`hNull`). Then `η′ = 1/a`
is the fundamental theorem of calculus, the travel identity `η(arrival s) = η(s) + χ` follows by
additivity of the integral, AC-17.1 gives the dilation `a(t_o)/a(t_e)`
(`flrw_time_dilation_of_null_ray`), and AC-17.2 gives `d_L = (1 + z)² a(t_e) S` without the
separate hypothesis `hτ` (`flrw_distance_duality_of_null_ray`). Remaining inputs: `hNull`, the
redshift `1 + z = a(t_o)/a(t_e)`, the received-flux law with conserved photon number and the
comoving area radius `S = S_k(χ)`. Added by Claude Opus 5.5 medium (built and verified as
`Astrophysics.AC17FLRWNullRayDuality`, merged into this module on 2026-12-25).
-/

namespace Coelestis.Astrophysics

set_option autoImplicit false

/-- FLRW conformal time `η(t) = ∫₀ᵗ ds / a(s)`. -/
noncomputable def flrwConformalTime (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (a s)⁻¹

/-- The conformal time has derivative `1 / a(t)`. -/
theorem flrwConformalTime_hasDerivAt {a : ℝ → ℝ} (ha : Continuous a)
    (hpos : ∀ s, 0 < a s) (t : ℝ) :
    HasDerivAt (flrwConformalTime a) (a t)⁻¹ t := by
  have hc : Continuous fun s => (a s)⁻¹ := ha.inv₀ fun s => (hpos s).ne'
  show HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, (a s)⁻¹) (a t)⁻¹ t
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The radial null condition gives a fixed conformal travel time. -/
theorem flrwConformalTime_travel {a arrival : ℝ → ℝ} {χ : ℝ} (ha : Continuous a)
    (hpos : ∀ s, 0 < a s) (hNull : ∀ s, ∫ u in s..arrival s, (a u)⁻¹ = χ) (s : ℝ) :
    flrwConformalTime a (arrival s) = flrwConformalTime a s + χ := by
  have hc : Continuous fun u => (a u)⁻¹ := ha.inv₀ fun u => (hpos u).ne'
  unfold flrwConformalTime
  rw [← hNull s, intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s (arrival s))]

/-- **Cosmological time dilation from the null ray.** The arrival-time derivative is
`a(t_o) / a(t_e)`. -/
theorem flrw_time_dilation_of_null_ray {a arrival : ℝ → ℝ} {χ t τ : ℝ}
    (ha : Continuous a) (hpos : ∀ s, 0 < a s) (hArrival : HasDerivAt arrival τ t)
    (hNull : ∀ s, ∫ u in s..arrival s, (a u)⁻¹ = χ) :
    τ = a (arrival t) / a t :=
  flrw_arrival_time_dilation (flrwConformalTime a) arrival (hpos t)
    (flrwConformalTime_hasDerivAt ha hpos t) (flrwConformalTime_hasDerivAt ha hpos (arrival t))
    hArrival (flrwConformalTime_travel ha hpos hNull)

/-- **Distance duality from the null ray.** With the time dilation derived rather than assumed,
`d_L = (1 + z)² d_A` where `d_A = a(t_e) S`. -/
theorem flrw_distance_duality_of_null_ray {a arrival : ℝ → ℝ}
    {χ t τ S z rate energy dL : ℝ}
    (ha : Continuous a) (hpos : ∀ s, 0 < a s) (hArrival : HasDerivAt arrival τ t)
    (hNull : ∀ s, ∫ u in s..arrival s, (a u)⁻¹ = χ)
    (hS : 0 < S) (hrate : 0 < rate) (henergy : 0 < energy) (hdL : 0 < dL)
    (hz : 1 + z = a (arrival t) / a t)
    (hflux : (rate / τ) * (energy / (1 + z)) / (a (arrival t) * S) ^ 2 =
      (rate * energy) / dL ^ 2) :
    dL = (1 + z) ^ 2 * (a t * S) :=
  flrw_distance_duality_of_photon_transport (hpos t) (hpos (arrival t)) hS hrate henergy hdL hz
    (flrw_time_dilation_of_null_ray ha hpos hArrival hNull) rfl hflux

end Coelestis.Astrophysics
