import CoelestisShared.Physlib.Relativity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Cosmological redshift from the propagation of successive wave crests (AC-30)

Theory. In a spatially flat FLRW universe a radial null ray obeys `c dt = a(t) dχ`, so a crest
emitted at time `s` from comoving distance `χ` reaches the comoving observer at the arrival time
`T s` fixed by `c ∫_s^{T s} dτ / a(τ) = χ`. Two crests emitted at `tₑ` and `tₑ + δₑ` arrive at
`T tₑ` and `T (tₑ + δₑ)`. From this integral condition alone, the arrival time is
differentiable with `T'(tₑ) = a(T tₑ) / a(tₑ)`, so the ratio of received to emitted crest
intervals `δ₀ / δₑ = (T (tₑ + δₑ) - T tₑ) / δₑ` tends to `a₀ / aₑ` as `δₑ → 0`. Reading
frequencies as inverse crest intervals, `νₑ / ν₀ = a₀ / aₑ`, which is the Physlib definition
`1 + z = a(t₀) / a(t)` of `Cosmology.FLRW.redshift` (AC-07). The definition is thereby derived
from light propagation.

Setting and assumptions (all explicit hypotheses):
* the scale factor `a : ℝ → ℝ` is continuous and positive on an open interval `I` of cosmic time
  (no differentiability of `a` is needed);
* `c > 0` and the emission time `tₑ` lies in `I`;
* for every emission time `s` near `tₑ`, the arrival time `T s` lies in `I` and satisfies the
  radial null condition `c * ∫ τ in s..T s, 1 / a τ = χ` with one comoving distance `χ`
  (emitter and observer at fixed comoving positions).
The arrival-time function `T` is not assumed differentiable or continuous. The FLRW version uses
Physlib's `FLRW` model, its interval `U.I` and its `comovingDistance`.

Proof sketch. `F x = ∫_{tₑ}^x dτ / a` has strict derivative `1 / a x > 0` on `I`, so it is
strictly increasing there, and the null condition reads `F (T s) = F s + χ / c`. The 1D inverse
function theorem gives a local inverse `L` of `F` at `T tₑ`. Since `F` is injective on `I`,
`T = L ∘ (F + χ / c)` near `tₑ`, and the chain rule gives `T'(tₑ) = a(T tₑ) · (1 / a tₑ)`.

Related: AC-17.1 (`Coelestis.Astrophysics.flrw_arrival_time_dilation`) obtains the same ratio
from a conformal time when the arrival time is already known to be differentiable; here
differentiability follows from the comoving-distance integral.

Not covered: radiation as a wave field (crests are treated as null rays), nonradial rays,
peculiar velocities, and the second-order distance–redshift expansion with the deceleration
parameter `q₀`, which remains open for AC-07. Radial null rays obey the same integral condition
in every FLRW spatial geometry, but only that condition is used here.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Set Cosmology
open scoped Topology

/-- Arrival-time dilation from the radial null condition: if the crest emitted at `s` arrives at
`T s` with `c ∫_s^{T s} dτ / a = χ` for all `s` near `tₑ`, and `a` is continuous and positive on
an open interval, then `T` is differentiable at `tₑ` with derivative `a(T tₑ) / a(tₑ)`. -/
theorem radial_null_arrival_hasDerivAt {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    {a T : ℝ → ℝ} (ha : ContinuousOn a I) (hpos : ∀ x ∈ I, 0 < a x)
    {c χ tₑ : ℝ} (hc : 0 < c) (htₑ : tₑ ∈ I)
    (hArrival : ∀ᶠ s in 𝓝 tₑ, T s ∈ I ∧ c * ∫ τ in s..T s, 1 / a τ = χ) :
    HasDerivAt T (a (T tₑ) / a tₑ) tₑ := by
  have hT₀ : T tₑ ∈ I ∧ c * ∫ τ in tₑ..T tₑ, 1 / a τ = χ := hArrival.self_of_nhds
  have hg : ContinuousOn (fun τ => 1 / a τ) I :=
    continuousOn_const.div ha fun x hx => (hpos x hx).ne'
  have hint : ∀ x ∈ I, ∀ y ∈ I,
      IntervalIntegrable (fun τ => 1 / a τ) MeasureTheory.volume x y :=
    fun x hx y hy => (hg.mono (hIc.uIcc_subset hx hy)).intervalIntegrable
  have hdiv : ∀ {J : ℝ}, c * J = χ → J = χ / c := by
    intro J hJ
    rw [eq_div_iff hc.ne']
    linear_combination hJ
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => ∫ τ in tₑ..x, 1 / a τ := ⟨_, rfl⟩
  have hFd : ∀ x ∈ I, HasStrictDerivAt F (1 / a x) x := by
    intro x hx
    subst hF
    exact intervalIntegral.integral_hasStrictDerivAt_right (hint tₑ htₑ x hx)
      (hg.stronglyMeasurableAtFilter hI x hx) (hg.continuousAt (hI.mem_nhds hx))
  have hFsub : ∀ s ∈ I, ∀ x ∈ I, F x - F s = ∫ τ in s..x, 1 / a τ := by
    intro s hs x hx
    subst hF
    exact intervalIntegral.integral_interval_sub_left (hint tₑ htₑ x hx) (hint tₑ htₑ s hs)
  have hmono : StrictMonoOn F I := by
    refine strictMonoOn_of_deriv_pos (convex_iff_ordConnected.mpr hIc)
      (fun x hx => (hFd x hx).hasDerivAt.continuousAt.continuousWithinAt) fun x hx => ?_
    rw [hI.interior_eq] at hx
    rw [(hFd x hx).hasDerivAt.deriv]
    exact one_div_pos.mpr (hpos x hx)
  have hne : (1 / a (T tₑ)) ≠ 0 := (one_div_pos.mpr (hpos _ hT₀.1)).ne'
  obtain ⟨L, hLd, hR, hLl⟩ : ∃ L : ℝ → ℝ,
      HasStrictDerivAt L (1 / a (T tₑ))⁻¹ (F (T tₑ)) ∧
      (∀ᶠ y in 𝓝 (F (T tₑ)), F (L y) = y) ∧ (∀ᶠ x in 𝓝 (T tₑ), L (F x) = x) :=
    ⟨_, (hFd _ hT₀.1).to_localInverse hne, (hFd _ hT₀.1).eventually_right_inverse hne,
      (hFd _ hT₀.1).eventually_left_inverse hne⟩
  have hΦ0 : F tₑ + χ / c = F (T tₑ) := by
    have h1 := hFsub tₑ htₑ (T tₑ) hT₀.1
    have h2 := hdiv hT₀.2
    linarith
  have hΦd : HasDerivAt (fun s => F s + χ / c) (1 / a tₑ) tₑ :=
    (hFd tₑ htₑ).hasDerivAt.add_const (χ / c)
  have hΦtend : Tendsto (fun s => F s + χ / c) (𝓝 tₑ) (𝓝 (F (T tₑ))) := by
    rw [← hΦ0]
    exact hΦd.continuousAt.tendsto
  have hLT : L (F (T tₑ)) = T tₑ := hLl.self_of_nhds
  have hLcont : Tendsto L (𝓝 (F (T tₑ))) (𝓝 (T tₑ)) := by
    have h := hLd.hasDerivAt.continuousAt.tendsto
    rwa [hLT] at h
  have hLI : ∀ᶠ y in 𝓝 (F (T tₑ)), L y ∈ I := hLcont.eventually (hI.eventually_mem hT₀.1)
  have hEq : T =ᶠ[𝓝 tₑ] fun s => L (F s + χ / c) := by
    filter_upwards [hΦtend.eventually (hR.and hLI), hArrival, hI.eventually_mem htₑ]
      with s hs hsT hsI
    obtain ⟨hFL, hLs⟩ : F (L (F s + χ / c)) = F s + χ / c ∧ L (F s + χ / c) ∈ I := hs
    show T s = L (F s + χ / c)
    refine hmono.injOn hsT.1 hLs ?_
    have h1 := hFsub s hsI (T s) hsT.1
    have h2 := hdiv hsT.2
    rw [hFL]
    linarith
  have hcomp : HasDerivAt (fun s => L (F s + χ / c)) ((1 / a (T tₑ))⁻¹ * (1 / a tₑ)) tₑ := by
    have hL' : HasDerivAt L (1 / a (T tₑ))⁻¹ (F tₑ + χ / c) := by
      rw [hΦ0]
      exact hLd.hasDerivAt
    exact hL'.comp tₑ hΦd
  refine (hcomp.congr_of_eventuallyEq hEq).congr_deriv ?_
  rw [one_div, one_div, inv_inv, div_eq_mul_inv]

/-- The ratio of received to emitted crest intervals, `δ₀ / δₑ`, tends to `a(T tₑ) / a(tₑ)` as
the emitted interval `δₑ` tends to zero. -/
theorem radial_null_crest_interval_ratio_tendsto {I : Set ℝ} (hI : IsOpen I)
    (hIc : I.OrdConnected) {a T : ℝ → ℝ} (ha : ContinuousOn a I) (hpos : ∀ x ∈ I, 0 < a x)
    {c χ tₑ : ℝ} (hc : 0 < c) (htₑ : tₑ ∈ I)
    (hArrival : ∀ᶠ s in 𝓝 tₑ, T s ∈ I ∧ c * ∫ τ in s..T s, 1 / a τ = χ) :
    Tendsto (fun δ : ℝ => (T (tₑ + δ) - T tₑ) / δ) (𝓝[≠] 0) (𝓝 (a (T tₑ) / a tₑ)) := by
  have h := radial_null_arrival_hasDerivAt hI hIc ha hpos hc htₑ hArrival
  exact (hasDerivAt_iff_tendsto_slope_zero.mp h).congr fun δ => by
    simp only [smul_eq_mul, div_eq_inv_mul]

/-- In a Physlib FLRW model, if the crest emitted at `s` reaches the observer at `T s` across a
fixed line-of-sight comoving distance `χ`, the limiting ratio of received to emitted crest
intervals equals `1 + z` with Physlib's redshift `z` between arrival and emission. -/
theorem flrw_one_add_redshift_eq_crest_interval_ratio (U : FLRW) (c : SpeedOfLight)
    {χ tₑ : ℝ} {T : ℝ → ℝ} (htₑ : (⟨tₑ⟩ : Time) ∈ U.I)
    (hArrival : ∀ᶠ s in 𝓝 tₑ, (⟨T s⟩ : Time) ∈ U.I ∧ U.comovingDistance c ⟨s⟩ ⟨T s⟩ = χ) :
    Tendsto (fun δ : ℝ => (T (tₑ + δ) - T tₑ) / δ) (𝓝[≠] 0)
      (𝓝 (1 + U.redshift ⟨T tₑ⟩ ⟨tₑ⟩)) := by
  let S := {τ : ℝ | (⟨τ⟩ : Time) ∈ U.I}
  have hS : IsOpen S := U.isOpen_I.preimage Time.toRealCLE.symm.continuous
  have hSc : S.OrdConnected := ⟨fun _ hx _ hy _ hz => U.mk_mem_I_of_mem_Icc hx hy hz⟩
  have ha : ContinuousOn (fun τ : ℝ => U.a ⟨τ⟩) S :=
    U.differentiableOn_a.continuousOn.comp Time.toRealCLE.symm.continuous.continuousOn
      fun _ h => h
  rw [FLRW.one_add_redshift]
  exact radial_null_crest_interval_ratio_tendsto (I := S) (a := fun τ : ℝ => U.a ⟨τ⟩)
    (T := T) (c := (c : ℝ)) (χ := χ) (tₑ := tₑ) hS hSc ha (fun x hx => U.a_pos ⟨x⟩ hx)
    c.val_pos htₑ (hArrival.mono fun s hs => ⟨hs.1, hs.2⟩)

end Coelestis.Astrophysics
