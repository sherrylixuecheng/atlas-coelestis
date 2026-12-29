import Coelestis.MaterialsResponse.SpinWave

/-!
# Tests for MR-09 · Spin waves and the Bloch T^{3/2} law

1. **The hypotheses can hold together**: `J = S = a = 1` (positive) satisfy the hypotheses of the
   zero-set and small-`k` theorems, `D = kT = 1` those of the Bloch scaling, and the ring theorem
   applies to the spin-1/2 ring of 3 sites (`twiceSpin = 1`).
2. **Known answer**: at the zone boundary `k = π/a` in one dimension, `ħω = 2JS(1 − cos π) = 4JS`;
   at the zone corner `(π, π, π)/a` in three dimensions, `ħω = 12JS`.
3. **Known answer**: `ħω` vanishes at the reciprocal-lattice vector `(2π/a, 0, 0)` and not at
   `(π/a, 0, 0)`.
4. **Known answer**: for `D = 2`, `kT = 8` the Bloch prefactor is `(8/2)^{3/2} = 8`.
5. **Bloch's constant is nonzero**: `0 < C`, so together with `C < ∞` the scaling statement is not
   the trivial `0 = 0` or `∞ = ∞`.
-/

namespace Coelestis.MaterialsResponse.SpinWaveTest

open Coelestis.MaterialsResponse MeasureTheory Filter
open scoped Topology

/-- Test 1: the hypotheses hold together, and the theorems apply. -/
example : magnonEnergy (d := 2) 1 1 1 0 = 0 :=
  (magnonEnergy_eq_zero_iff one_pos one_pos one_ne_zero 0).2 fun _ => ⟨0, by simp⟩

example : Tendsto (fun k : EuclideanSpace ℝ (Fin 3) => magnonEnergy 1 1 1 k / ‖k‖ ^ 2) (𝓝[≠] 0)
    (𝓝 1) := by
  simpa using tendsto_magnonEnergy_div_norm_sq (d := 3) 1 1 one_pos

example : ∫ k, blochIntegrand 1 1 k = (1 / 1 : ℝ) ^ ((3 : ℝ) / 2) * ∫ q, blochIntegrand 1 1 q :=
  integral_bloch_scaling one_pos one_pos

example (q : ZMod 3) :=
  quadraticMagnon_oneMagnon_energy (N := 3) 1 1 one_ne_zero 1 q

/-- Test 2: zone-boundary energy `4JS` in one dimension. -/
example (J S : ℝ) :
    magnonEnergy J S 1 (EuclideanSpace.single (0 : Fin 1) Real.pi) = 4 * J * S := by
  rw [magnonEnergy_eq, Fin.sum_univ_one]
  simp
  ring

/-- Test 2: zone-corner energy `12JS` in three dimensions. -/
example (J S : ℝ) :
    magnonEnergy J S 1 (WithLp.toLp 2 fun _ : Fin 3 => Real.pi) = 12 * J * S := by
  rw [magnonEnergy_eq, Fin.sum_univ_three]
  simp
  ring

/-- Test 3: zero at the reciprocal-lattice vector `(2π/a, 0, 0)`, here with `a = 2`. -/
example : magnonEnergy 1 1 2 (EuclideanSpace.single (0 : Fin 3) Real.pi) = 0 := by
  refine (magnonEnergy_eq_zero_iff one_pos one_pos two_ne_zero _).2 fun i => ?_
  fin_cases i
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

/-- Test 3: nonzero at `(π/a, 0, 0)`, here with `a = 1`. -/
example : magnonEnergy 1 1 1 (EuclideanSpace.single (0 : Fin 3) Real.pi) ≠ 0 := by
  rw [Ne, magnonEnergy_eq_zero_iff one_pos one_pos one_ne_zero]
  intro h
  obtain ⟨n, hn⟩ := h 0
  have h0 : (EuclideanSpace.single (0 : Fin 3) Real.pi) 0 = Real.pi := by simp
  rw [h0, div_one] at hn
  have h1 : (1 : ℝ) = 2 * n := by
    have hpi := Real.pi_pos.ne'
    have : Real.pi * 1 = Real.pi * (2 * n) := by linarith
    exact mul_left_cancel₀ hpi this
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

/-- Test 4: Bloch prefactor `(kT/D)^{3/2} = 8` for `D = 2`, `kT = 8`. -/
example : ∫ k, blochIntegrand 2 8 k = 8 * ∫ q, blochIntegrand 1 1 q := by
  rw [integral_bloch_scaling (by norm_num) (by norm_num)]
  congr 1
  rw [show (8 / 2 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Test 5: Bloch's constant `C = ∫⁻ dq/(e^{q²} − 1)` is positive. -/
example : 0 < ∫⁻ q, ENNReal.ofReal (blochIntegrand 1 1 q) := by
  have hmeas : Measurable fun q => ENNReal.ofReal (blochIntegrand 1 1 q) := by
    unfold blochIntegrand
    fun_prop
  rw [lintegral_pos_iff_support hmeas]
  set c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 2
  refine (Metric.measure_ball_pos volume c one_pos).trans_le (measure_mono fun q hq => ?_)
  have hc : ‖c‖ = 2 := by simp [c]
  have hq0 : 0 < ‖q‖ := by
    have := norm_sub_norm_le c q
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hq
    linarith
  simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, blochIntegrand,
    one_mul, div_one]
  have : 1 < Real.exp (‖q‖ ^ 2) := Real.one_lt_exp_iff.2 (by positivity)
  have : 0 < Real.exp (‖q‖ ^ 2) - 1 := by linarith
  positivity

end Coelestis.MaterialsResponse.SpinWaveTest

/-! ### MR-09 restore tests (Claude Opus 5.5 medium, 2026-12-25)

6. **Known answer**: for `D = 2`, `kT = 8` the Bloch integral is `8 π^{3/2} ζ(3/2)`.
7. **Known answer through the vendor link**: at `D = kT = 1`, `(2π)⁻³ C = (1/(4π))^{3/2} ζ(3/2)`,
   the zero-gap value of the vendored radial density. -/

namespace Coelestis.MaterialsResponse.SpinWaveTest

open Coelestis.MaterialsResponse Real

/-- Test 6. -/
example : ∫ k, blochIntegrand 2 8 k = 8 * (π ^ ((3 : ℝ) / 2) * (riemannZeta (3 / 2)).re) := by
  rw [integral_blochIntegrand_eq (by norm_num) (by norm_num)]
  have h : (8 / 2 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (8 / 2 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h]

/-- Test 7. -/
example : 1 / (2 * π) ^ 3 * ∫ k, blochIntegrand 1 1 k =
    (1 / (4 * π * 1)) ^ ((3 : ℝ) / 2) * (riemannZeta (3 / 2)).re := by
  rw [integral_blochIntegrand_eq_magnonDensity one_pos one_pos,
    Stoodfast.Materials.BlochSpinWave.magnonDensity_eq one_pos one_pos le_rfl,
    Stoodfast.Materials.BlochSpinWave.polylog,
    ← Stoodfast.Materials.BlochSpinWave.tsum_eq_zeta_three_halves]
  simp

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Test 6 (known answer, MR-09.16): at `kT = 4πD` (`D = 1`) the magnon density per volume is
exactly `ζ(3/2)`. -/
example : 1 / (2 * Real.pi) ^ 3 * ∫ k, blochIntegrand 1 (4 * Real.pi) k =
    (riemannZeta (3 / 2)).re := by
  rw [bloch_magnonDensity_zeta one_pos (by positivity)]
  rw [mul_one, div_self (by positivity), Real.one_rpow, mul_one]

/-- Test 7 (known answer, MR-09.17 with the scaling MR-09.6): for `D = 2`, `kT = 8`,
`∫_{ℝ³} d³k/(e^{2k²/8} − 1) = (8/2)^{3/2} C = 8 π^{3/2} ζ(3/2)`. -/
example : ∫ k, blochIntegrand 2 8 k =
    8 * (Real.pi ^ ((3 : ℝ) / 2) * (riemannZeta (3 / 2)).re) := by
  rw [integral_bloch_scaling (by norm_num) (by norm_num), integral_blochIntegrand_one]
  congr 1
  rw [show (8 / 2 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end Coelestis.MaterialsResponse.SpinWaveTest
