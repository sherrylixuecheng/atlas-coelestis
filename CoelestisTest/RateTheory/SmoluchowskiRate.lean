import Coelestis.RateTheory.SmoluchowskiRate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# Smoluchowski rate: unit absorbing sphere

With `D = R = c∞ = 1` the profile `1 − 1/r` satisfies every hypothesis of `smoluchowski_flux`
jointly: it is differentiable off the origin, `r² c′(r) = 1` is constant, it vanishes at `r = 1`
and tends to `1` at infinity. Known answers: `k = 4π` for `D = R = 1`, and the profile with
`c∞ = 2`, `R = 1` equals `1` at `r = 2`.
-/

set_option autoImplicit false

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory Filter Topology

private theorem unitProfile_eq : smoluchowskiProfile 1 1 = fun y => 1 - y⁻¹ := by
  funext y
  simp [smoluchowskiProfile, one_div]

private theorem unitProfile_hasDerivAt (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (smoluchowskiProfile 1 1) ((s ^ 2)⁻¹) s := by
  have h : HasDerivAt (fun y : ℝ => 1 - y⁻¹) (0 - -(s ^ 2)⁻¹) s :=
    (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_inv hs)
  rw [unitProfile_eq]
  convert h using 1
  ring

/-- Non-vacuity: the hypotheses of `smoluchowski_flux` hold together for the unit sphere. -/
example :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
      DifferentiableOn ℝ (smoluchowskiProfile 1 1) (Set.Ioi 1) ∧
      (∀ r ∈ Set.Ioi (1 : ℝ),
        HasDerivAt (fun s => s ^ 2 * deriv (smoluchowskiProfile 1 1) s) 0 r) ∧
      ContinuousWithinAt (smoluchowskiProfile 1 1) (Set.Ici 1) 1 ∧
      smoluchowskiProfile 1 1 1 = 0 ∧
      Tendsto (smoluchowskiProfile 1 1) atTop (𝓝 1) := by
  refine ⟨one_pos, one_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact (unitProfile_hasDerivAt r (ne_of_gt (zero_lt_one.trans hr))).differentiableAt
      |>.differentiableWithinAt
  · intro r hr
    have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr
    have hEq : (fun s => s ^ 2 * deriv (smoluchowskiProfile 1 1) s) =ᶠ[𝓝 r]
        fun _ => (1 : ℝ) := by
      filter_upwards [lt_mem_nhds hr0] with s hs
      rw [(unitProfile_hasDerivAt s hs.ne').deriv]
      exact mul_inv_cancel₀ (pow_ne_zero 2 hs.ne')
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hEq
  · exact (unitProfile_hasDerivAt 1 one_ne_zero).continuousAt.continuousWithinAt
  · simp [smoluchowskiProfile]
  · have hOne : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    rw [unitProfile_eq]
    simpa using hOne.sub tendsto_inv_atTop_zero

/-- Known answer: `k = 4π` for unit diffusion coefficient and radius. -/
example : smoluchowskiRate 1 1 = 4 * Real.pi := by
  simp [smoluchowskiRate]

/-- Known answer: half the bulk value is reached at twice the absorption radius. -/
example : smoluchowskiProfile 2 1 2 = 1 := by
  norm_num [smoluchowskiProfile]

end CoelestisTest.RateTheory
