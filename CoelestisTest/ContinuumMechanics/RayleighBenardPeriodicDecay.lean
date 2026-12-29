import CoelestisStatements.ContinuumMechanics.RayleighBenardPeriodicDecay

/-!
A nonzero decaying fundamental sine mode at spacing π and Rayleigh number
225π⁴/32, strictly between the continuum minimum and the periodic threshold.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set

private noncomputable def periodicWitnessRa : ℝ := 225 * Real.pi ^ 4 / 32

private theorem witness_above_continuum :
    27 * Real.pi ^ 4 / 4 < periodicWitnessRa := by
  unfold periodicWitnessRa
  have h : 0 < Real.pi ^ 4 := by positivity
  linarith

private theorem period_bound (j : ℕ) (hj : 0 < j) :
    8 * Real.pi ^ 4 ≤ (((j : ℝ) * Real.pi) ^ 2 + Real.pi ^ 2) ^ 3 /
      ((j : ℝ) * Real.pi) ^ 2 := by
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  let x := ((j : ℝ) * Real.pi) ^ 2
  let b := Real.pi ^ 2
  have hWavenumber : Real.pi ≤ (j : ℝ) * Real.pi := by
    simpa using mul_le_mul_of_nonneg_right hj₁ Real.pi_pos.le
  have hbx : b ≤ x := pow_le_pow_left₀ Real.pi_pos.le hWavenumber 2
  have hb : 0 < b := sq_pos_of_pos Real.pi_pos
  have hx : 0 < x := hb.trans_le hbx
  have hFactor : 0 ≤ x ^ 2 + 4 * b * x - b ^ 2 := by
    have hSq := pow_le_pow_left₀ hb.le hbx 2
    have hMul := mul_nonneg hb.le hx.le
    linarith
  have hBound : 8 * b ^ 2 * x ≤ (x + b) ^ 3 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (x - b) * (x ^ 2 + 4 * b * x - b ^ 2) := mul_nonneg (sub_nonneg.mpr hbx) hFactor
      _ = _ := by ring
  rw [show Real.pi ^ 4 = b ^ 2 by dsimp [b]; ring]
  exact (le_div_iff₀ hx).mpr hBound

private noncomputable def sineProfile (c z : ℝ) : ℝ := c * Real.sin (Real.pi * z)

private theorem vertical_sine_profile (c : ℝ) :
    rayleighBenardVertical Real.pi (sineProfile c) = sineProfile (-2 * Real.pi ^ 2 * c) := by
  have hFirst : deriv (sineProfile c) = fun z => c * (Real.pi * Real.cos (Real.pi * z)) := by
    funext z
    have h := (((hasDerivAt_id z).const_mul Real.pi).sin).const_mul c
    simp only [id, mul_one] at h
    rw [show sineProfile c = fun x => c * Real.sin (Real.pi * x) from rfl, h.deriv]
    ring
  have hSecond (z : ℝ) : deriv (deriv (sineProfile c)) z = -Real.pi ^ 2 * sineProfile c z := by
    rw [hFirst]
    have h := ((((hasDerivAt_id z).const_mul Real.pi).cos).const_mul Real.pi).const_mul c
    simp only [id, mul_one] at h
    rw [h.deriv]
    simp only [sineProfile]
    ring
  funext z
  rw [rayleighBenardVertical, hSecond]
  simp only [sineProfile]
  ring

private noncomputable def e (t : ℝ) : ℝ := Real.exp (-(Real.pi ^ 2 / 8) * t)
private noncomputable def w (t : ℝ) : ℝ → ℝ := sineProfile ((15 * Real.pi ^ 2 / 8) * e t)
private noncomputable def θ (t : ℝ) : ℝ → ℝ := sineProfile (e t)

private theorem derivative_e (t : ℝ) : HasDerivAt e (-(Real.pi ^ 2 / 8) * e t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-(Real.pi ^ 2 / 8))).exp
  change HasDerivAt (fun s => Real.exp (-(Real.pi ^ 2 / 8) * s)) _ t
  convert h using 1
  unfold e
  ring

example : 27 * Real.pi ^ 4 / 4 < periodicWitnessRa ∧ θ 0 (1 / 2) = 1 ∧
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0,
      ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2) ≤
        K * (∫ z in (0 : ℝ)..1, (w 0 z ^ 2 + θ 0 z ^ 2)) * Real.exp (-c * t) := by
  refine ⟨witness_above_continuum, ?_, ?_⟩
  · have h : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [θ, sineProfile, h]
    simp [e]
  let wDot : ℝ → ℝ → ℝ := fun t => sineProfile ((15 * Real.pi ^ 6 / 32) * e t)
  let θDot : ℝ → ℝ → ℝ := fun t => sineProfile (-(Real.pi ^ 2 / 8) * e t)
  refine rayleigh_periodic_field_l2_decay Real.pi 1 periodicWitnessRa
    (8 * Real.pi ^ 4) Real.pi_pos one_pos
    (by
      unfold periodicWitnessRa
      have h : 0 < Real.pi ^ 4 := by positivity
      linarith)
    period_bound 1 Nat.one_pos Real.pi (by simp)
    w θ wDot θDot ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t; unfold w sineProfile; fun_prop
  · intro t; rw [w, vertical_sine_profile]; unfold sineProfile; fun_prop
  · intro t; unfold θ sineProfile; fun_prop
  · intro t; simp [w, sineProfile]
  · intro t; simp [w, sineProfile, Real.sin_pi]
  · intro t; rw [w, vertical_sine_profile]; simp [sineProfile]
  · intro t; rw [w, vertical_sine_profile]; simp [sineProfile, Real.sin_pi]
  · intro t; simp [θ, sineProfile]
  · intro t; simp [θ, sineProfile, Real.sin_pi]
  · simp only [w, vertical_sine_profile, sineProfile, e]; fun_prop
  · unfold θ sineProfile e; fun_prop
  · exact (by unfold wDot sineProfile e; fun_prop : Continuous fun p : ℝ × ℝ => wDot p.1 p.2).continuousOn
  · exact (by unfold θDot sineProfile e; fun_prop : Continuous fun p : ℝ × ℝ => θDot p.1 p.2).continuousOn
  · intro t _ z
    simp only [w, vertical_sine_profile, sineProfile]
    have h := ((derivative_e t).const_mul (-2 * Real.pi ^ 2 * (15 * Real.pi ^ 2 / 8))).mul_const
      (Real.sin (Real.pi * z))
    convert h using 1
    · funext s; ring
    · simp only [wDot, sineProfile]; ring
  · intro t _ z
    exact (derivative_e t).mul_const (Real.sin (Real.pi * z))
  · intro t _ z _
    simp only [wDot, w, θ, vertical_sine_profile, sineProfile, periodicWitnessRa]
    ring
  · intro t _ z _
    simp only [θDot, w, θ, vertical_sine_profile, sineProfile]
    ring

end Coelestis.ContinuumMechanics
