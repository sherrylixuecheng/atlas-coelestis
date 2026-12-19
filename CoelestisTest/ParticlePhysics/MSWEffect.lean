import Coelestis.ParticlePhysics.MSWEffect

/-!
# Tests for PP-25 · MSW effect

1. **The hypotheses can hold together** (the statements are not vacuous): `E = 1`, `Δm² = 1`,
   `θ = π/4`, `G_F = N_e = 1` satisfy `E ≠ 0`, `Δm² ≠ 0` and
   `(cos 2θ - A/Δm²)² + sin² 2θ > 0`, as needed by `mswHamiltonian_diagonalize`; and the resonance
   hypotheses `Δm² ≠ 0`, `sin 2θ ≠ 0` hold at `θ = π/4`.
2. **Known answers**:
   * no mixing, `θ = 0`: the Hamiltonian is `diag(-Δm²/(4E) + √2 G_F N_e, Δm²/(4E))`;
   * the matter term `A = 2√2 G_F N_e E` is `2√2` at `G_F = N_e = E = 1`;
   * maximal vacuum mixing `θ = π/4` with `A = Δm² = 1`: `sin² 2θ_m = 1/2` and `Δm²_m = √2`;
   * `θ = π/8` (`cos 2θ = sin 2θ = √2/2`), `Δm² = 1`: resonance at `A = √2/2`, `sin² 2θ_m = 1`;
   * vacuum `A = 0`: `θ_m = θ` at `θ = π/6`.
-/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics Matrix Real

/-- Test 1: the hypotheses of `mswHamiltonian_diagonalize` are satisfiable. -/
example : ∃ θ Δm2 E GF Ne : ℝ, E ≠ 0 ∧ Δm2 ≠ 0 ∧
    0 < (Real.cos (2 * θ) - mswA GF Ne E / Δm2) ^ 2 + Real.sin (2 * θ) ^ 2 :=
  ⟨π / 4, 1, 1, 1, 1, one_ne_zero, one_ne_zero, by
    rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]; positivity⟩

/-- Test 1: the hypotheses of `msw_resonance` are satisfiable. -/
example : ∃ θ Δm2 : ℝ, Δm2 ≠ 0 ∧ Real.sin (2 * θ) ≠ 0 :=
  ⟨π / 4, 1, one_ne_zero, by rw [show 2 * (π / 4) = π / 2 by ring, Real.sin_pi_div_two]; norm_num⟩

/-- Known answer: without vacuum mixing the matter Hamiltonian is diagonal. -/
example (Δm2 E GF Ne : ℝ) :
    mswHamiltonian 0 Δm2 E GF Ne =
      diagonal ![-(Δm2 / (4 * E)) + √2 * GF * Ne, Δm2 / (4 * E)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mswHamiltonian, ccPotential]

/-- Known answer: `A = 2√2` at `G_F = N_e = E = 1`, and `A = 2E·V`. -/
example : mswA 1 1 1 = 2 * √2 ∧ mswA 1 1 1 = 2 * 1 * ccPotential 1 1 :=
  ⟨by simp [mswA], mswA_eq 1 1 1⟩

private lemma sin_cos_pi_div_two : Real.sin (2 * (π / 4)) = 1 ∧ Real.cos (2 * (π / 4)) = 0 := by
  rw [show 2 * (π / 4) = π / 2 by ring]; exact ⟨Real.sin_pi_div_two, Real.cos_pi_div_two⟩

/-- Known answer: maximal vacuum mixing with `A = Δm² = 1` gives `sin² 2θ_m = 1/2`. -/
example : Real.sin (2 * mswAngle (π / 4) 1 1) ^ 2 = 1 / 2 := by
  obtain ⟨hs, hc⟩ := sin_cos_pi_div_two
  rw [msw_sin_sq_two_angle _ _ _ (by rw [hs, hc]; norm_num), hs, hc]; norm_num

/-- Known answer: maximal vacuum mixing with `A = Δm² = 1` gives `Δm²_m = √2`. -/
example : mswSplitting (π / 4) 1 1 = √2 := by
  obtain ⟨hs, hc⟩ := sin_cos_pi_div_two
  rw [(mswSplitting_eq _ _ _ one_ne_zero).1, hs, hc]; norm_num

/-- Known answer: at `θ = π/8`, `Δm² = 1` the resonance `A = cos(π/4) = √2/2` gives maximal mixing. -/
example : Real.sin (2 * mswAngle (π / 8) 1 (√2 / 2)) ^ 2 = 1 := by
  have h2 : 2 * (π / 8) = π / 4 := by ring
  refine ((msw_resonance (π / 8) 1 (√2 / 2) one_ne_zero ?_).1).mpr ?_
  · rw [h2, Real.sin_pi_div_four]; positivity
  · rw [h2, Real.cos_pi_div_four, one_mul]

/-- Known answer: in vacuum the matter angle is the vacuum angle, here `θ = π/6`. -/
example : mswAngle (π / 6) 1 0 = π / 6 :=
  (msw_vacuum_limit (π / 6) 1 1 0).2.2.2.1
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Known answer: in vacuum the factor is `1` and the splitting is `Δm²`. -/
example (θ Δm2 : ℝ) : mswFactor θ Δm2 0 = 1 ∧ mswSplitting θ Δm2 0 = Δm2 :=
  ⟨(msw_vacuum_limit θ Δm2 1 0).1, (msw_vacuum_limit θ Δm2 1 0).2.1⟩

end Coelestis.ParticlePhysics.Test
