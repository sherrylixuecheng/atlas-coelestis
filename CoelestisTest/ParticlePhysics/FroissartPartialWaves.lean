import Coelestis.ParticlePhysics.FroissartPartialWaves

/-! A nonzero s-wave satisfies the decay model with exponent zero and has weighted sum one. -/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

private def unitSWave (ℓ : ℕ) : ℝ := if ℓ = 0 then 1 else 0

private theorem unitSWave_sum :
    (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * unitSWave ℓ) = 1 := by
  rw [tsum_eq_single 0]
  · simp [unitSWave]
  · intro ℓ hℓ
    simp [unitSWave, hℓ]

private lemma unitSWave_log_bound {s : ℝ} (hs : Real.exp 1 ≤ s) : 1 / s ≤ 25 * Real.log s ^ 2 := by
  have hNonneg (ℓ : ℕ) : 0 ≤ unitSWave ℓ := by
    simp only [unitSWave]
    split <;> norm_num
  have hUnitarity (ℓ : ℕ) : unitSWave ℓ ≤ 1 := by
    simp only [unitSWave]
    split <;> norm_num
  have hEnvelope (ℓ : ℕ) : unitSWave ℓ ≤ s ^ 0 * Real.exp (-(ℓ : ℝ) / Real.sqrt s) := by
    cases ℓ with
    | zero => simp [unitSWave]
    | succ ℓ => simp [unitSWave, (Real.exp_pos _).le]
  have h := partial_wave_log_sq unitSWave 0 hs hNonneg hUnitarity hEnvelope
  rw [unitSWave_sum] at h
  norm_num at h
  simpa only [one_div] using h

/-- Concrete energy `s = e²`: the bound reads `e⁻² ≤ 25 · 2² = 100`. -/
example : 1 / Real.exp 2 ≤ 100 := by
  have h := unitSWave_log_bound (s := Real.exp 2) (Real.exp_le_exp.mpr (by norm_num))
  rw [Real.log_exp] at h
  linarith

/-- Cutoff bound with `L = 1`, `q = 0`: the s-wave has an empty tail beyond `ℓ = 0`, so the
weighted sum `1` is at most `(1 + 2)² = 9`. -/
example : (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * unitSWave ℓ) ≤ 9 := by
  have h := partial_wave_cutoff_bound unitSWave 1 (q := 0) le_rfl zero_lt_one
    (fun ℓ => by simp only [unitSWave]; split <;> norm_num)
    (fun ℓ => by simp only [unitSWave]; split <;> norm_num)
    (fun j => by
      cases j with
      | zero => simp [unitSWave]
      | succ j => simp [unitSWave])
  norm_num at h
  exact h

end Coelestis.ParticlePhysics
