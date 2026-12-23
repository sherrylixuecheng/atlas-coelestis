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
  let z := fun τ : ℝ => U.redshift t₀ ⟨τ⟩
  let D := fun τ : ℝ => U.properDistance (U.comovingDistance c ⟨τ⟩ t₀) t₀
  have ha₀ := U.a_ne_zero ht₀
  have hz₀ : z t₀.val = 0 := by simp [z, FLRW.redshift, div_self ha₀]
  have hD₀ : D t₀.val = 0 := by simp [D, FLRW.properDistance, FLRW.comovingDistance]
  have hz : HasDerivAt z (-hubbleConstant U.a t₀) t₀.val := by
    have ha := Time.hasDerivAt_mk_of_differentiableAt (U.differentiableAt_a ht₀)
    have h := ((hasDerivAt_const t₀.val (U.a t₀)).div ha ha₀).sub_const 1
    refine h.congr_deriv ?_
    have hEq := (Time.deriv_eq_of_hasDerivAt (f := U.redshift t₀) h).symm.trans
      (U.deriv_redshift ht₀)
    simpa only [show U.redshift t₀ t₀ = 0 from hz₀, add_zero, neg_one_mul] using hEq
  have hD : HasDerivAt D (-(c : ℝ)) t₀.val := by
    let S := {τ : ℝ | (⟨τ⟩ : Time) ∈ U.I}
    have hS : IsOpen S := U.isOpen_I.preimage Time.toRealCLE.symm.continuous
    have hf : ContinuousOn (fun τ : ℝ => 1 / U.a ⟨τ⟩) S :=
      continuousOn_const.div (U.differentiableOn_a.continuousOn.comp
        Time.toRealCLE.symm.continuous.continuousOn fun _ h => h) fun _ h => U.a_ne_zero h
    have h := intervalIntegral.integral_hasDerivAt_left (a := t₀.val) (b := t₀.val)
      (by simp) (hf.stronglyMeasurableAtFilter hS t₀.val ht₀)
      (hf.continuousAt (hS.mem_nhds ht₀))
    exact ((h.const_mul (c : ℝ)).const_mul (U.a t₀)).congr_deriv (by field_simp)
  have hc : -(c : ℝ) ≠ 0 := neg_ne_zero.mpr c.val_pos.ne'
  have hLim := hz.tendsto_slope.div hD.tendsto_slope hc
  rw [neg_div_neg_eq] at hLim
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := {t₀.val}ᶜ)] with τ hτ
  have hne : τ - t₀.val ≠ 0 := sub_ne_zero.mpr hτ
  change slope z t₀.val τ / slope D t₀.val τ = z τ / D τ
  rw [slope_def_field, slope_def_field, hz₀, hD₀, sub_zero, sub_zero,
    div_div_div_cancel_right₀ hne]

end Coelestis.Astrophysics
