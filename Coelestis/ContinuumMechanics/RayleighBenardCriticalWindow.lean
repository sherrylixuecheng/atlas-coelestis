import Coelestis.ContinuumMechanics.RayleighBenard
import Coelestis.ContinuumMechanics.RayleighBenardGrowth

/-!
# FL-20 · Free-free neutral-curve isolation near onset

For each vertical sine mode the neutral curve is `(a+b)^3/a`, with
horizontal squared wave number a > 0 and vertical squared wave number
b = (nπ)^2. Factor the excess over that mode's minimum. The factor gives
a quantitative restriction on horizontal wave numbers near onset.
Below the second vertical threshold only the fundamental mode can
have its neutral value at or below the supplied Rayleigh number.
At the global critical value the admissible mode and positive wave
number are unique. The argument applies to the linear free-free
dispersion model and makes no assertion about nonlinear evolution.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- The neutral-curve excess over the minimum of a fixed vertical mode. -/
theorem rayleigh_benard_neutral_curve_excess (a b : ℝ) (ha : 0 < a) :
    (a + b) ^ 3 / a - 27 * b ^ 2 / 4 = (2 * a - b) ^ 2 * (a + 4 * b) / (4 * a) := by
  field_simp [ha.ne'] <;> ring

/-- Below the second vertical threshold, the neutral curve admits only
the fundamental vertical mode, with an explicit bound on its horizontal mismatch. -/
theorem rayleigh_benard_neutral_window (k Ra : ℝ) (n : ℕ) (hk : 0 < k) (hn : 1 ≤ n)
    (hUpper : Ra < 108 * Real.pi ^ 4)
    (hNeutral : (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 ≤ Ra) :
    n = 1 ∧ (2 * k ^ 2 - Real.pi ^ 2) ^ 2 ≤ 4 * (Ra - 27 * Real.pi ^ 4 / 4) := by
  let a := k ^ 2
  let b := ((n : ℝ) * Real.pi) ^ 2
  have ha : 0 < a := sq_pos_of_pos hk
  have hb : 0 ≤ b := sq_nonneg _
  have hExcess := rayleigh_benard_neutral_curve_excess a b ha
  have hPos : 0 ≤ (a + b) ^ 3 / a - 27 * b ^ 2 / 4 := by
    rw [hExcess]
    positivity
  have hnOne : n = 1 := by
    by_contra hnne
    have hnTwo : 2 ≤ n := by omega
    have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hnTwo
    have hfactor : 2 * Real.pi ≤ (n : ℝ) * Real.pi :=
      mul_le_mul_of_nonneg_right hnReal Real.pi_pos.le
    have hSquare : (2 * Real.pi) ^ 2 ≤ b :=
      pow_le_pow_left₀ (by positivity) hfactor 2
    have hFourth : ((2 * Real.pi) ^ 2) ^ 2 ≤ b ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hSquare 2
    change (a + b) ^ 3 / a ≤ Ra at hNeutral
    nlinarith only [hNeutral, hPos, hFourth, hUpper]
  refine ⟨hnOne, ?_⟩
  have hb1 : b = Real.pi ^ 2 := by simp [b, hnOne]
  have hDifference : (2 * a - b) ^ 2 / 4 ≤ (a + b) ^ 3 / a - 27 * b ^ 2 / 4 := by
    rw [hExcess]
    apply (le_div_iff₀ (by positivity : 0 < 4 * a)).2
    have hprod := mul_nonneg (sq_nonneg (2 * a - b)) (show 0 ≤ 4 * b by positivity)
    nlinarith only [hprod]
  have hbsq : b ^ 2 = Real.pi ^ 4 := by rw [hb1]; ring
  rw [hbsq] at hDifference
  change (a + b) ^ 3 / a ≤ Ra at hNeutral
  rw [← hb1]
  change (2 * a - b) ^ 2 ≤ _
  linarith only [hNeutral, hDifference]

/-- The critical value is attained only by the fundamental vertical mode
and the positive horizontal wave number π/√2. -/
theorem rayleigh_benard_neutral_critical_iff (k : ℝ) (n : ℕ) (hk : 0 < k) (hn : 1 ≤ n) :
    (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 = 27 * Real.pi ^ 4 / 4 ↔
      n = 1 ∧ k = Real.pi / Real.sqrt 2 := by
  constructor
  · intro he
    have hUpper : 27 * Real.pi ^ 4 / 4 < 108 * Real.pi ^ 4 := by
      nlinarith only [pow_pos Real.pi_pos 4]
    obtain ⟨hn1, hgap⟩ :=
      rayleigh_benard_neutral_window k (27 * Real.pi ^ 4 / 4) n hk hn hUpper he.le
    have hzero : 2 * k ^ 2 - Real.pi ^ 2 = 0 := by
      apply sq_eq_zero_iff.1
      exact le_antisymm (by simpa only [sub_self, mul_zero] using hgap) (sq_nonneg _)
    have hcrit : 0 < Real.pi / Real.sqrt 2 := by positivity
    have hsquare : (Real.pi / Real.sqrt 2) ^ 2 = Real.pi ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine ⟨hn1, (sq_eq_sq₀ hk.le hcrit.le).1 ?_⟩
    rw [hsquare]
    linarith only [hzero]
  · rintro ⟨rfl, rfl⟩
    simpa using rayleigh_benard_free_free_neutral_minimum.2

/-- A nondecaying free-free sine mode below the second vertical threshold
is nonoscillatory and satisfies the fundamental-mode horizontal bound. -/
theorem rayleigh_benard_nondamped_mode_window (k Ra Pr : ℝ) (n : ℕ) (σ : ℂ)
    (hk : 0 < k) (hn : 1 ≤ n) (hPr : 0 < Pr) (hσ : 0 ≤ σ.re)
    (hUpper : Ra < 108 * Real.pi ^ 4)
    (hDisp : let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
      (σ + (q : ℂ)) * (σ + ((Pr * q : ℝ) : ℂ)) * (q : ℂ) =
        ((Pr * Ra * k ^ 2 : ℝ) : ℂ)) :
    σ.im = 0 ∧ n = 1 ∧
      (2 * k ^ 2 - Real.pi ^ 2) ^ 2 ≤ 4 * (Ra - 27 * Real.pi ^ 4 / 4) := by
  have ha := sq_pos_of_pos hk
  have hq : 0 < k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 := add_pos_of_pos_of_nonneg ha (sq_nonneg _)
  obtain ⟨hreal, hNeutral⟩ := rayleigh_benard_nondamped_mode_real hq ha hPr hσ hDisp
  exact ⟨hreal, rayleigh_benard_neutral_window k Ra n hk hn hUpper hNeutral⟩

end Coelestis.ContinuumMechanics
