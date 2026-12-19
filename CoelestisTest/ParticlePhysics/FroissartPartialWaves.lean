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

example {s : ℝ} (hs : Real.exp 1 ≤ s) : 1 / s ≤ 25 * Real.log s ^ 2 := by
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

end Coelestis.ParticlePhysics
