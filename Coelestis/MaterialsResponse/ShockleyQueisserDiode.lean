import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Detailed-balance diode power (MR-15)

In the ideal nondegenerate radiative diode model, positive photogeneration
and positive dark saturation current give the reduced diode current
G−D(exp(v)−1), where v is voltage in thermal units. The open-circuit voltage
and differential condition for an interior maximum-power point follow.
Spectral black-body integration and numerical efficiency optimization are
outside this reduced-model result.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Open circuit and the ideal radiative maximum-power stationarity equation. -/
theorem radiative_diode_voltage_relations (generation dark v : ℝ)
    (hDark : 0 < dark) (hGeneration : 0 < generation) :
    let current := fun x : ℝ => generation - dark * (Real.exp x - 1)
    (current v = 0 ↔ v = Real.log (1 + generation / dark)) ∧
    (deriv (fun x => x * current x) v = 0 ↔
      (1 + v) * Real.exp v = 1 + generation / dark) := by
  dsimp
  have hRatio : 0 < 1 + generation / dark := by positivity
  have hExp : v = Real.log (1 + generation / dark) ↔
      Real.exp v = 1 + generation / dark := by
    constructor
    · intro h; rw [h, Real.exp_log hRatio]
    · intro h; exact Real.exp_injective (h.trans (Real.exp_log hRatio).symm)
  have hQuotient : generation / dark * dark = generation := div_mul_cancel₀ _ hDark.ne'
  have hPower : HasDerivAt (fun x => x * (generation - dark * (Real.exp x - 1)))
      (generation + dark - ((1 + v) * Real.exp v) * dark) v := by
    have hCurrent := ((Real.hasDerivAt_exp v).sub_const 1).const_mul dark
    exact ((hasDerivAt_id v).mul (hCurrent.const_sub generation)).congr_deriv (by
      dsimp
      ring)
  constructor
  · rw [hExp]
    constructor
    · intro h
      apply mul_right_cancel₀ hDark.ne'
      calc
        _ = dark + generation := by linarith
        _ = _ := by rw [add_mul, one_mul, hQuotient]
    · intro h
      have hScaled := congrArg (fun x : ℝ => x * dark) h
      rw [add_mul, one_mul, hQuotient] at hScaled
      linarith
  · rw [hPower.deriv]
    constructor
    · intro h
      apply mul_right_cancel₀ hDark.ne'
      calc
        _ = dark + generation := by linarith
        _ = _ := by rw [add_mul, one_mul, hQuotient]
    · intro h
      have hScaled := congrArg (fun x : ℝ => x * dark) h
      rw [(show (1 + generation / dark) * dark = dark + generation by
        rw [add_mul, one_mul, hQuotient])] at hScaled
      linarith

/-- The radiative diode has a unique global power maximizer on nonnegative
voltages, strictly below open circuit. -/
theorem radiative_diode_optimum (G D : ℝ) (hG : 0 < G) (hD : 0 < D) :
    let power := fun x : ℝ => x * (G - D * (Real.exp x - 1))
    ∃ v : ℝ, 0 < v ∧ v < Real.log (1 + G / D) ∧
      (1 + v) * Real.exp v = 1 + G / D ∧ power v = D * Real.exp v * v^2 ∧
      ∀ x : ℝ, 0 ≤ x → x ≠ v → power x < power v := by
  intro power
  let r := 1 + G / D
  let f := fun x : ℝ => (1 + x) * Real.exp x
  have hr : 1 < r := lt_add_of_pos_right _ (div_pos hG hD)
  have hlog := Real.log_pos hr
  have hl : f 0 < r := by simpa [f] using hr
  have hu : r < f (Real.log r) := by
    unfold f
    rw [Real.exp_log (zero_lt_one.trans hr)]
    exact lt_mul_of_one_lt_left (zero_lt_one.trans hr) (lt_add_of_pos_right _ hlog)
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc hlog.le
    (show ContinuousOn f _ by unfold f; fun_prop) (show r ∈ Set.Icc (f 0) (f (Real.log r)) from ⟨hl.le,hu.le⟩)
  have hvl : 0 < v := hv.1.lt_of_ne (by intro h; rw [← h] at he; exact hl.ne he)
  have hvu : v < Real.log r := hv.2.lt_of_ne (by intro h; rw [h] at he; exact hu.ne he.symm)
  have hg : G = D * ((1 + v) * Real.exp v - 1) := by
    change (1 + v) * Real.exp v = 1 + G / D at he
    rw [he]; field_simp; ring
  refine ⟨v,hvl,hvu,he,?_,?_⟩
  · unfold power; rw [hg]; ring
  intro x hx hne
  have hxexp : (1 + x - v) * Real.exp v ≤ Real.exp x := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-v)) (Real.exp_pos v).le
    rw [← Real.exp_add, sub_add_cancel] at h
    linarith
  have hgap := mul_pos (mul_pos hD (Real.exp_pos v)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  unfold power
  rw [hg]
  linarith only [hgap, mul_le_mul_of_nonneg_left hxexp (mul_nonneg hx hD.le)]

end Coelestis.MaterialsResponse
