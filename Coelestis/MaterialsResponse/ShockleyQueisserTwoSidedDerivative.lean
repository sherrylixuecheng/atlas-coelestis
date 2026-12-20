import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation
import Coelestis.MaterialsResponse.ShockleyQueisserInfiniteSpectrum
import Coelestis.MaterialsResponse.ShockleyQueisserParentAssembly

/-!
# MR-15 · Two-sided positive-gap derivative

The full Planck photon tail has an ordinary derivative at every positive gap;
the left side uses the reversed interval-integral representation.  Human
route: Shockley--Queisser detailed balance (1961),
https://doi.org/10.1063/1.1736034.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

/-- The full Planck photon tail has a two-sided derivative at every positive gap.
The left side uses the reversed interval integral representation. -/
theorem planckPhotonTail_hasDerivAt_twoSided (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    HasDerivAt (sqPhotonTail T) (-planckPhotonSpectrum T g) g := by
  have hgcont : ContinuousAt (planckPhotonSpectrum T) g := by
    unfold planckPhotonSpectrum
    apply (continuousAt_id.pow 2).div
    · exact (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const T)).sub continuousAt_const
    · exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hg hT)))
  have hmeas : StronglyMeasurableAtFilter (planckPhotonSpectrum T) (𝓝 g) volume := by
    apply ContinuousAt.stronglyMeasurableAtFilter (s := Ioo (g / 2) (3 * g / 2)) (μ := volume) (isOpen_Ioo)
    · intro y hy
      unfold planckPhotonSpectrum
      apply (continuousAt_id.pow 2).div
      · exact (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const T)).sub continuousAt_const
      · exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (lt_trans (by linarith) hy.1) hT)))
    · exact mem_Ioo.mpr ⟨by linarith, by linarith⟩
  have hInt : IntervalIntegrable (planckPhotonSpectrum T) volume g g := by simp
  have hright := intervalIntegral.integral_hasDerivAt_right hInt hmeas hgcont
  have hleft := intervalIntegral.integral_hasDerivAt_left hInt hmeas hgcont
  have hderiv : HasDerivAt (fun x : ℝ => sqPhotonTail T g +
      ∫ e in x..g, planckPhotonSpectrum T e) (-planckPhotonSpectrum T g) g := by
    convert (hasDerivAt_const g (sqPhotonTail T g)).add hleft using 1 <;> simp
  apply hderiv.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (show g / 2 < g by linarith) (show g < 3 * g / 2 by linarith)] with x hx
  have hxpos : 0 < x := lt_trans (by positivity) hx.1
  by_cases hgx : g ≤ x
  · have hIntg := planck_photonSpectrum_integrableOn T g hT hg
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi hIntg hgx
    rw [show sqPhotonTail T g + ∫ e in x..g, planckPhotonSpectrum T e =
      sqPhotonTail T g - ∫ e in g..x, planckPhotonSpectrum T e by rw [intervalIntegral.integral_symm]; ring]
    change (∫ e in Ioi x, planckPhotonSpectrum T e) =
      (∫ e in Ioi g, planckPhotonSpectrum T e) - ∫ e in g..x, planckPhotonSpectrum T e
    linarith
  · have hxg : x ≤ g := le_of_not_ge hgx
    have hIntx := planck_photonSpectrum_integrableOn T x hT hxpos
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi hIntx hxg
    change (∫ e in Ioi x, planckPhotonSpectrum T e) =
      (∫ e in Ioi g, planckPhotonSpectrum T e) + ∫ e in x..g, planckPhotonSpectrum T e
    linarith

/-- Fixed-voltage detailed-balance power has a full gap derivative at a positive gap. -/
theorem sqPower_hasDerivAt_gap_twoSided (source cell gain emission g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < g) :
    HasDerivAt (fun b : ℝ => sqPower source cell gain emission b v)
      (v * (-gain * planckPhotonSpectrum source g +
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) g := by
  have hsTail := planckPhotonTail_hasDerivAt_twoSided source g hs hg
  have hcTail := planckPhotonTail_hasDerivAt_twoSided cell g hc hg
  unfold sqPower
  have hinner := (hsTail.const_mul gain).sub
    (hcTail.const_mul (emission * (Real.exp v - 1)))
  convert hinner.const_mul v using 1 <;>
    simp only [Pi.sub_apply, Pi.mul_apply, sub_eq_add_neg, mul_add, add_mul,
      mul_assoc, mul_comm, mul_left_comm] <;> (try funext y) <;> ring

/-! The full Planck tail now supplies the derivative premise needed by the
interior branch of the global detailed-balance optimum. -/
theorem sq_global_gap_endpoint_or_interior_stationarity_unconditional
    (source cell gain emission : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (g = 0 ∨
        gain * planckPhotonSpectrum source g =
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) := by
  obtain ⟨g, v, hgap, hv, _, _, hGlobal⟩ :=
    sq_global_power_maximum source cell gain emission hs hc hg he
  by_cases hzero : g = 0
  · exact ⟨g, v, hgap, hv, Or.inl hzero⟩
  · have hpos : 0 < g := lt_of_le_of_ne hgap (Ne.symm hzero)
    have hStationary := sq_global_gap_endpoint_or_interior_stationarity
      source cell gain emission g v hs hc hgap hv hGlobal
      (sqPower_hasDerivAt_gap_twoSided source cell gain emission g v hs hc hpos)
    exact ⟨g, v, hgap, hv, hStationary⟩

end Coelestis.MaterialsResponse
