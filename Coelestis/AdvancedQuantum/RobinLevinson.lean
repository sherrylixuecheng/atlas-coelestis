import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# QA-39 · Levinson phase count for a free half-line with a Robin boundary

For the free scalar half-line equation with boundary u′(0) = −a u(0), the standing wave
cos(kx + δ) has phase δ = arctan(a/k) relative to Neumann reflection. A negative-energy
decaying exponential e^(−κx), κ > 0, meets the boundary exactly when κ = a.
Taking the phase limits gives π times the number of such modes minus 1/2 for
nonzero a. At a = 0 the constant zero-energy mode accounts for the change in the
threshold correction. This uses explicit normal modes; the general short-range
potential theorem and the spectral realization on L² are outside this model.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Standing-wave phase relative to the free Neumann boundary. -/
noncomputable def robinPhase (a k : ℝ) : ℝ := Real.arctan (a / k)

/-- The exponentially decaying mode at energy −κ², with κ > 0 and value 1 at the boundary. -/
noncomputable def robinDecayMode (κ x : ℝ) : ℝ := Real.exp (-κ * x)

/-- Candidate positive decay rates, with each normal mode counted once. -/
noncomputable def robinDecayRates (a : ℝ) : Finset ℝ :=
  ({a} : Finset ℝ).filter (fun κ => 0 < κ)

/-- A positive-energy standing wave solves the free equation and obeys the Robin boundary. -/
theorem robin_standingWave_boundary (a k : ℝ) (hk : 0 < k) :
    (∀ x : ℝ, deriv (deriv (fun y : ℝ => Real.cos (k * y + robinPhase a k))) x =
      -k ^ 2 * Real.cos (k * x + robinPhase a k)) ∧
    deriv (fun x : ℝ => Real.cos (k * x + robinPhase a k)) 0 =
      -a * Real.cos (robinPhase a k) := by
  have hLinear (x : ℝ) : HasDerivAt (fun y => k * y + robinPhase a k) k x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul k).add_const (robinPhase a k)
  have hDeriv : deriv (fun x : ℝ => Real.cos (k * x + robinPhase a k)) =
      fun x => -Real.sin (k * x + robinPhase a k) * k :=
    funext fun x => (hLinear x).cos.deriv
  refine ⟨fun x => ?_, ?_⟩
  · rw [hDeriv]
    have h := (((hLinear x).sin).neg.mul_const k).deriv
    change deriv (fun y => -Real.sin (k * y + robinPhase a k) * k) x = _ at h
    rw [h]
    ring
  · rw [hDeriv]
    simp only [mul_zero, zero_add]
    unfold robinPhase
    rw [Real.sin_arctan, Real.cos_arctan]
    field_simp

/-- The negative-energy exponential solves the free equation, and its boundary condition
selects exactly the positive rates in the finite mode count. -/
theorem robin_decayMode_characterization (a κ : ℝ) (hκ : 0 < κ) :
    (∀ x : ℝ, deriv (deriv (robinDecayMode κ)) x = κ ^ 2 * robinDecayMode κ x) ∧
    Tendsto (robinDecayMode κ) atTop (𝓝 0) ∧
    (deriv (robinDecayMode κ) 0 = -a * robinDecayMode κ 0 ↔ κ ∈ robinDecayRates a) := by
  have hD (x : ℝ) : HasDerivAt (robinDecayMode κ) (robinDecayMode κ x * -κ) x := by
    change HasDerivAt (fun y => Real.exp (-κ * y)) (Real.exp (-κ * x) * -κ) x
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id x).const_mul (-κ)).exp
  have hDeriv : deriv (robinDecayMode κ) = fun x => robinDecayMode κ x * -κ :=
    funext fun x => (hD x).deriv
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [hDeriv, ((hD x).mul_const (-κ)).deriv]
    ring
  · exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  · simp [hDeriv, robinDecayMode, robinDecayRates, hκ]

/-- The free half-line Levinson relation with the Robin threshold correction.
The constant threshold mode obeys the boundary precisely in the Neumann case. -/
theorem robin_levinson_phase_count (a : ℝ) :
    Tendsto (robinPhase a) atTop (𝓝 0) ∧
    Tendsto (robinPhase a) (𝓝[>] 0)
      (𝓝 ((↑(robinDecayRates a).card - (if a = 0 then 0 else (1 : ℝ) / 2)) * Real.pi)) ∧
    (deriv (fun _ : ℝ => (1 : ℝ)) 0 = -a * 1 ↔ a = 0) := by
  refine ⟨?_, ?_, by simp⟩
  · have h := Real.continuous_arctan.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.const_mul a)
    change Tendsto (fun k : ℝ => Real.arctan (a / k)) atTop (𝓝 0)
    simpa [Function.comp_def, div_eq_mul_inv] using h
  · have hLim (c : ℝ) : Tendsto (fun k : ℝ => c - Real.arctan (k / a))
        (𝓝[>] 0) (𝓝 c) := by
      have hCont : Continuous (fun k : ℝ => c - Real.arctan (k / a)) := by fun_prop
      simpa using (hCont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rcases lt_trichotomy a 0 with hNeg | rfl | hPos
    · convert (hLim (-(Real.pi / 2))).congr' ?_ using 1
      · simp [robinDecayRates, Finset.filter_singleton, not_lt.mpr hNeg.le, hNeg.ne]
        ring
      · filter_upwards [self_mem_nhdsWithin] with k hk
        have hk' : 0 < k := hk
        simpa [robinPhase, inv_div] using (Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hk' hNeg)).symm
    · have hEmpty : robinDecayRates 0 = ∅ := by
        simp [robinDecayRates, Finset.filter_singleton]
      rw [hEmpty]
      change Tendsto (fun k : ℝ => Real.arctan (0 / k)) _ _
      simp
    · convert (hLim (Real.pi / 2)).congr' ?_ using 1
      · simp [robinDecayRates, Finset.filter_singleton, hPos, hPos.ne']
        ring
      · filter_upwards [self_mem_nhdsWithin] with k hk
        have hk' : 0 < k := hk
        simpa [robinPhase, inv_div] using (Real.arctan_inv_of_pos (div_pos hk' hPos)).symm

end Coelestis.AdvancedQuantum
