import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation
import Coelestis.MaterialsResponse.ShockleyQueisserInfiniteSpectrum
import Coelestis.MaterialsResponse.ShockleyQueisserParentAssembly
import Coelestis.MaterialsResponse.ShockleyQueisserBandGapDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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

/-- On the positive half-line the Planck photon spectrum is continuous: its
denominator `exp (e / T) - 1` is strictly positive there. -/
private lemma planckSpectrum_continuousOn_pos (T : ℝ) (hT : 0 < T) :
    ContinuousOn (planckPhotonSpectrum T) (Ioi 0) := by
  intro e he
  have hden : Real.exp (e / T) - 1 ≠ 0 := by
    have hlt : 1 < Real.exp (e / T) := Real.one_lt_exp_iff.mpr (div_pos he hT)
    linarith
  have hnum : ContinuousAt (fun x : ℝ => x ^ 2) e := (continuous_pow 2).continuousAt
  have hexp : ContinuousAt (fun x : ℝ => Real.exp (x / T) - 1) e :=
    ((Real.continuous_exp.comp (continuous_id.div_const T)).sub continuous_const).continuousAt
  exact (hnum.div hexp hden).continuousWithinAt

/-- The full Planck photon tail has a two-sided derivative at every positive gap.
The left side uses the reversed interval integral representation. -/
theorem planckPhotonTail_hasDerivAt_twoSided (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    HasDerivAt (sqPhotonTail T) (-planckPhotonSpectrum T g) g := by
  -- Anchor the tail at the fixed lower point `a = g / 2`, so that near `g`
  -- the tail is a constant minus `∫ a..x`, and differentiate in the upper limit.
  set a : ℝ := g / 2 with ha
  have haPos : 0 < a := by positivity
  have hag : a < g := by linarith
  have hcont := planckSpectrum_continuousOn_pos T hT
  have hgMem : g ∈ Ioi (0 : ℝ) := hg
  have hIntervalInt : IntervalIntegrable (planckPhotonSpectrum T) volume a g := by
    apply ContinuousOn.intervalIntegrable
    refine hcont.mono ?_
    intro e he
    rw [uIcc_of_le hag.le] at he
    exact lt_of_lt_of_le haPos he.1
  have hFTC : HasDerivAt (fun x : ℝ => ∫ e in a..x, planckPhotonSpectrum T e)
      (planckPhotonSpectrum T g) g :=
    intervalIntegral.integral_hasDerivAt_right hIntervalInt
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi g hgMem)
      (hcont.continuousAt (Ioi_mem_nhds hg))
  have hModel : HasDerivAt
      (fun x : ℝ => sqPhotonTail T a - ∫ e in a..x, planckPhotonSpectrum T e)
      (-planckPhotonSpectrum T g) g := by
    have hDiff := (hasDerivAt_const g (sqPhotonTail T a)).sub hFTC
    rw [zero_sub] at hDiff
    exact hDiff
  refine hModel.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hag] with x hx
  have hxPos : 0 < x := lt_trans haPos hx
  have hSplit := intervalIntegral.integral_Ioi_sub_Ioi'
    (planck_photonSpectrum_integrableOn T a hT haPos)
    (planck_photonSpectrum_integrableOn T x hT hxPos)
  unfold sqPhotonTail
  linarith

/-- Fixed-voltage detailed-balance power has a full gap derivative at a positive gap. -/
theorem sqPower_hasDerivAt_gap_twoSided (source cell gain emission g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < g) :
    HasDerivAt (fun b : ℝ => sqPower source cell gain emission b v)
      (v * (-gain * planckPhotonSpectrum source g +
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) g := by
  have hSource := (planckPhotonTail_hasDerivAt_twoSided source g hs hg).const_mul gain
  have hCell := (planckPhotonTail_hasDerivAt_twoSided cell g hc hg).const_mul
    (emission * (Real.exp v - 1))
  have hPower := (hSource.sub hCell).const_mul v
  have hFun : (fun b : ℝ => sqPower source cell gain emission b v) =
      fun b => v * (gain * sqPhotonTail source b -
        emission * (Real.exp v - 1) * sqPhotonTail cell b) := by
    funext b
    simp only [sqPower]
    ring
  rw [hFun]
  convert hPower using 1
  ring

/-! The full Planck tail now supplies the derivative premise needed by the
interior branch of the global detailed-balance optimum. -/
theorem sq_global_gap_endpoint_or_interior_stationarity_unconditional
    (source cell gain emission : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (g = 0 ∨
        gain * planckPhotonSpectrum source g =
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) := by
  obtain ⟨gStar, vStar, hgNonneg, hvPos, -, -, hBest⟩ :=
    sq_global_power_maximum source cell gain emission hs hc hg he
  refine ⟨gStar, vStar, hgNonneg, hvPos, ?_⟩
  rcases hgNonneg.eq_or_lt with hEq | hgPos
  · exact Or.inl hEq.symm
  · right
    -- A global maximum over nonnegative gaps is a local maximum at an interior gap,
    -- so Fermat's rule kills the two-sided gap derivative.
    have hMax : IsLocalMax (fun b : ℝ => sqPower source cell gain emission b vStar) gStar :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgPos) fun b hb =>
        hBest b vStar (le_of_lt hb) hvPos.le
    exact sqPower_gap_stationarity_of_critical source cell gain emission gStar vStar
      hs hc hgPos hvPos
      (hMax.hasDerivAt_eq_zero
        (sqPower_hasDerivAt_gap_twoSided source cell gain emission gStar vStar hs hc hgPos))

end Coelestis.MaterialsResponse
