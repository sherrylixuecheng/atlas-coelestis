import Coelestis.ContinuumMechanics.RayleighBenardPeriodicDecay
import Coelestis.ContinuumMechanics.RayleighBenardPeriodicThreshold

/-!
# Sharp periodic linear Rayleigh–Bénard stability (FL-71)

In the classical, horizontally separated free-free problem, the discrete
neutral threshold gives exponential vertical energy decay at every allowed
positive horizontal wavenumber below threshold. At and above threshold a
minimizing wavenumber has a real time-dependent fundamental sine solution
with positive initial vertical energy. Its energy is constant at threshold
and strictly increasing above it.

The equivalence concerns decay of each positive horizontal mode individually.
It does not require or assert a rate uniform over the horizontal lattice.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ContinuumMechanics

open private rayleighBenardVertical_sine from Coelestis.ContinuumMechanics.RayleighBenardSineModes

/-- Classical separated evolution for the vertical velocity and temperature
on the unit plate interval. The endpoint conditions encode free isothermal plates. -/
structure RayleighBenardClassicalEvolution (k Pr Ra : ℝ)
    (w θ wDot θDot : ℝ → ℝ → ℝ) : Prop where
  velocity_smooth : ∀ t, ContDiff ℝ 2 (w t)
  laplacian_smooth : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t))
  temperature_smooth : ∀ t, ContDiff ℝ 2 (θ t)
  velocity_lower : ∀ t, w t 0 = 0
  velocity_upper : ∀ t, w t 1 = 0
  laplacian_lower : ∀ t, rayleighBenardVertical k (w t) 0 = 0
  laplacian_upper : ∀ t, rayleighBenardVertical k (w t) 1 = 0
  temperature_lower : ∀ t, θ t 0 = 0
  temperature_upper : ∀ t, θ t 1 = 0
  laplacian_continuous : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2)
  temperature_continuous : Continuous (fun p : ℝ × ℝ => θ p.1 p.2)
  laplacian_rate_continuous : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ)
  temperature_rate_continuous : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ)
  laplacian_rate : ∀ t > 0, ∀ z,
    HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t
  temperature_rate : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t
  momentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
    Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z
  heat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z

/-- Sum of the squared vertical L² norms of velocity and temperature. -/
noncomputable def rayleighBenardVerticalEnergy (w θ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2)

/-- Below the exact periodic threshold, each allowed mode decays exponentially. -/
theorem rayleigh_periodic_classical_decay (step Pr Ra : ℝ) (hStep : 0 < step) (hPr : 0 < Pr)
    (hRa : Ra < rayleighPeriodicThreshold step) (j : ℕ) (hj : 0 < j)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hEvolution : RayleighBenardClassicalEvolution ((j : ℝ) * step) Pr Ra w θ wDot θDot) :
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0, rayleighBenardVerticalEnergy w θ t ≤
      K * rayleighBenardVerticalEnergy w θ 0 * Real.exp (-c * t) := by
  rcases hEvolution with ⟨hw, hLw, hθ, hw₀, hw₁, hLw₀, hLw₁, hθ₀, hθ₁, hLwC, hθC,
    hwDotC, hθDotC, hwDot, hθDot, hMomentum, hHeat⟩
  exact rayleigh_periodic_field_l2_decay step Pr Ra (rayleighPeriodicThreshold step)
    hStep hPr hRa (rayleigh_periodic_threshold_lower step hStep) j hj _ rfl
    w θ wDot θDot hw hLw hθ hw₀ hw₁ hLw₀ hLw₁ hθ₀ hθ₁ hLwC hθC hwDotC hθDotC
    hwDot hθDot hMomentum hHeat

/-- At and above the threshold a minimizing mode has a real classical trajectory
with positive energy and exponent zero exactly at equality. -/
theorem rayleigh_periodic_classical_nondecay (step Pr Ra : ℝ) (hStep : 0 < step) (hPr : 0 < Pr)
    (hRa : rayleighPeriodicThreshold step ≤ Ra) :
    ∃ j : ℕ, 0 < j ∧ rayleighPeriodicFundamental ((j : ℝ) * step) = rayleighPeriodicThreshold step ∧
      ∃ (σ : ℝ) (w θ wDot θDot : ℝ → ℝ → ℝ), 0 ≤ σ ∧
        (σ = 0 ↔ Ra = rayleighPeriodicThreshold step) ∧
        RayleighBenardClassicalEvolution ((j : ℝ) * step) Pr Ra w θ wDot θDot ∧
        0 < rayleighBenardVerticalEnergy w θ 0 ∧
        ∀ t : ℝ, rayleighBenardVerticalEnergy w θ t =
          rayleighBenardVerticalEnergy w θ 0 * Real.exp (2 * σ * t) := by
  obtain ⟨j, hj, hMin⟩ := rayleigh_periodic_threshold_attained step
  let k := (j : ℝ) * step
  let q := k ^ 2 + Real.pi ^ 2
  have hk : 0 < k := mul_pos (by exact_mod_cast hj) hStep
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨σ, hσ, hDisp⟩ :=
    rayleigh_benard_nondamped_mode_exists hq (sq_pos_of_pos hk) hPr (hMin.le.trans hRa)
  have hAt : rayleighPeriodicThreshold step * k ^ 2 = q ^ 3 := by
    rw [← hMin]
    exact div_mul_cancel₀ _ (sq_pos_of_pos hk).ne'
  have hGap : σ * ((σ + (1 + Pr) * q) * q) =
      (Pr * k ^ 2) * (Ra - rayleighPeriodicThreshold step) := by
    calc
      _ = Pr * (Ra * k ^ 2 - q ^ 3) := by linear_combination hDisp
      _ = _ := by rw [← hAt]; ring
  have hZero : σ = 0 ↔ Ra = rayleighPeriodicThreshold step := by
    constructor
    · intro hz
      rw [hz, zero_mul] at hGap
      exact sub_eq_zero.mp ((mul_eq_zero.mp hGap.symm).resolve_left (by positivity))
    · intro hz
      rw [hz, sub_self, mul_zero] at hGap
      exact (mul_eq_zero.mp hGap).resolve_right (by positivity)
  let e := fun t : ℝ => Real.exp (σ * t)
  let B := σ + q
  let w := fun t => rayleighBenardSine 1 (B * e t)
  let θ := fun t => rayleighBenardSine 1 (e t)
  let wDot := fun t => rayleighBenardSine 1 (σ * (-q * (B * e t)))
  let θDot := fun t => rayleighBenardSine 1 (σ * e t)
  have hVertical (A : ℝ) :
      rayleighBenardVertical k (rayleighBenardSine 1 A) = rayleighBenardSine 1 (-q * A) := by
    simpa only [q, Nat.cast_one, one_mul] using rayleighBenardVertical_sine 1 k A
  have he (t : ℝ) : HasDerivAt e (σ * e t) t := by
    change HasDerivAt (fun s => Real.exp (σ * s)) _ t
    convert ((hasDerivAt_id' t).const_mul σ).exp using 1
    simp only [e, mul_one]
    ring
  have hSmooth (A : ℝ) : ContDiff ℝ 2 (rayleighBenardSine 1 A) := by
    unfold rayleighBenardSine
    fun_prop
  have hEvol : RayleighBenardClassicalEvolution k Pr Ra w θ wDot θDot := by
    refine ⟨fun _ => hSmooth _, ?_, fun _ => hSmooth _,
      fun _ => (rayleigh_benard_sine_plate_conditions 1 _).1,
      fun _ => (rayleigh_benard_sine_plate_conditions 1 _).2.1, ?_, ?_,
      fun _ => (rayleigh_benard_sine_plate_conditions 1 _).1,
      fun _ => (rayleigh_benard_sine_plate_conditions 1 _).2.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; simp only [w, hVertical]; exact hSmooth _
    · intro t; simp only [w, hVertical]; exact (rayleigh_benard_sine_plate_conditions 1 _).1
    · intro t; simp only [w, hVertical]; exact (rayleigh_benard_sine_plate_conditions 1 _).2.1
    · simp only [w, hVertical, rayleighBenardSine, e]; fun_prop
    · unfold θ rayleighBenardSine e; fun_prop
    · exact (by unfold wDot rayleighBenardSine e; fun_prop :
        Continuous fun p : ℝ × ℝ => wDot p.1 p.2).continuousOn
    · exact (by unfold θDot rayleighBenardSine e; fun_prop :
        Continuous fun p : ℝ × ℝ => θDot p.1 p.2).continuousOn
    · intro t _ z
      simp only [w, hVertical, wDot, rayleighBenardSine]
      convert (((he t).const_mul B).const_mul (-q)).mul_const
        (Real.sin (((1 : ℕ) : ℝ) * Real.pi * z)) using 1
      ring
    · intro t _ z
      exact (he t).mul_const (Real.sin (((1 : ℕ) : ℝ) * Real.pi * z))
    · intro t _ z _
      simp only [wDot, w, θ, hVertical, rayleighBenardSine, B]
      linear_combination -e t * Real.sin (((1 : ℕ) : ℝ) * Real.pi * z) * hDisp
    · intro t _ z _
      simp only [θDot, θ, w, hVertical, rayleighBenardSine, B]
      ring
  have hSinIntegral : ∫ z in (0 : ℝ)..1, Real.sin (Real.pi * z) ^ 2 = 1 / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) Real.pi_ne_zero,
      integral_sin_sq]
    simp
    field_simp
  have hEnergy (t : ℝ) : rayleighBenardVerticalEnergy w θ t = ((B ^ 2 + 1) / 2) * e t ^ 2 := by
    unfold rayleighBenardVerticalEnergy
    calc
      _ = ∫ z in (0 : ℝ)..1, ((B ^ 2 + 1) * e t ^ 2) * Real.sin (Real.pi * z) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro z _
        simp only [w, θ, rayleighBenardSine, Nat.cast_one, one_mul]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul, hSinIntegral]; ring
  have hEnergy₀ : rayleighBenardVerticalEnergy w θ 0 = (B ^ 2 + 1) / 2 := by
    rw [hEnergy]; simp [e]
  refine ⟨j, hj, hMin, σ, w, θ, wDot, θDot, hσ, hZero, hEvol, ?_, fun t => ?_⟩
  · rw [hEnergy₀]; positivity
  · rw [hEnergy, hEnergy₀]
    congr 1
    dsimp only [e]
    rw [pow_two, ← Real.exp_add]
    exact congrArg Real.exp (by ring)

/-- The exact threshold separates universal fixed-mode exponential decay
from the existence of a classical nondecaying trajectory. -/
theorem rayleigh_periodic_classical_stability_iff (step Pr Ra : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) :
    Ra < rayleighPeriodicThreshold step ↔
      ∀ j : ℕ, 0 < j → ∀ w θ wDot θDot : ℝ → ℝ → ℝ,
        RayleighBenardClassicalEvolution ((j : ℝ) * step) Pr Ra w θ wDot θDot →
        ∃ K > 0, ∃ c > 0, ∀ t ≥ 0, rayleighBenardVerticalEnergy w θ t ≤
          K * rayleighBenardVerticalEnergy w θ 0 * Real.exp (-c * t) := by
  constructor
  · intro h j hj w θ wDot θDot hEvol
    exact rayleigh_periodic_classical_decay step Pr Ra hStep hPr h j hj w θ wDot θDot hEvol
  · intro hDecay
    by_contra! hRa
    obtain ⟨j, hj, _, σ, w, θ, wDot, θDot, hσ, _, hEvol, hInitial, hEnergy⟩ :=
      rayleigh_periodic_classical_nondecay step Pr Ra hStep hPr hRa
    obtain ⟨K, hK, c, hc, hBound⟩ := hDecay j hj w θ wDot θDot hEvol
    let t : ℝ := Real.log (K + 1) / c
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) hc.le
    have hExp : Real.exp (-c * t) = (K + 1)⁻¹ := by
      rw [show -c * t = -Real.log (K + 1) by dsimp [t]; field_simp [hc.ne'],
        Real.exp_neg, Real.exp_log (by positivity)]
    have hLower : rayleighBenardVerticalEnergy w θ 0 ≤ rayleighBenardVerticalEnergy w θ t := by
      rw [hEnergy t]
      exact le_mul_of_one_le_right hInitial.le (Real.one_le_exp_iff.mpr (by positivity))
    have hUpper := hLower.trans (hBound t ht)
    rw [hExp, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < K + 1)] at hUpper
    nlinarith

end Coelestis.ContinuumMechanics
