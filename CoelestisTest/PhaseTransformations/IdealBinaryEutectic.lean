import Coelestis.PhaseTransformations.IdealBinaryEutectic

/-!
# Tests for the ideal binary eutectic

Catalogue id: not registered (proposed extension of PT-19 / PT-09). Written by Claude Opus 5.5 medium.

1. **Known answer (Schröder–van Laar exponent)**: for `ΔH = 2`, `T_m = 1`, `R = 1`, `T = 2`,
   `ln k = −2 (1/2 − 1) = 1`.
2. **Known answer (symmetric eutectic)**: for `R = 1`, `T_A = T_B = 1`, `ΔH_A = ΔH_B = 1`, the
   eutectic composition is `x_E = 1/2` by symmetry, so `k(T_E) = 1/2`, i.e.
   `1/T_E = 1 + ln 2`. The test checks `k(1/(1 + ln 2)) = 1/2` from the definition, that
   `(1/(1 + ln 2), 1/2)` is a eutectic point, and that the unique point of
   `idealEutectic_existsUnique` is exactly this pair.
3. **Non-vacuity**: solid Gibbs energies `0` and liquid Gibbs energies `ΔG_i(T)` satisfy every
   hypothesis of `idealEutectic_existsUnique` with the parameters of test 2.
-/

set_option autoImplicit false

namespace Coelestis.PhaseTransformations.Test

open Real Set

/-- Test 1: the Schröder–van Laar exponent at a point above the melting point. -/
example : Real.log (partitionRatio 2 1 1 2) = 1 := by
  rw [log_partitionRatio (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private theorem one_add_log_two_pos : 0 < 1 + Real.log 2 := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

/-- Test 2: from the definition, `k(1/(1 + ln 2)) = 1/2` for `ΔH = T_m = R = 1`. -/
private theorem symmetric_partitionRatio : partitionRatio 1 1 1 (1 / (1 + Real.log 2)) = 1 / 2 := by
  have hne : 1 + Real.log 2 ≠ 0 := one_add_log_two_pos.ne'
  have h : -fusionGibbs 1 1 (1 / (1 + Real.log 2)) / (1 * (1 / (1 + Real.log 2))) =
      -Real.log 2 := by
    unfold fusionGibbs
    field_simp; ring
  unfold partitionRatio
  rw [h, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Test 2: `(1/(1 + ln 2), 1/2)` is a eutectic point of the symmetric system. -/
private theorem symmetric_isEutecticPoint :
    IsEutecticPoint (fun _ => 0) (fun T => fusionGibbs 1 1 T) (fun _ => 0)
      (fun T => fusionGibbs 1 1 T) 1 (1 / (1 + Real.log 2)) (1 / 2) := by
  have hT : 0 < 1 / (1 + Real.log 2) := one_div_pos.2 one_add_log_two_pos
  have hk := symmetric_partitionRatio
  exact (isEutecticPoint_iff (TA := 1) (TB := 1) (ΔHA := 1) (ΔHB := 1) (x := 1 / 2)
    (GAs := fun _ => 0) (GAl := fun T => fusionGibbs 1 1 T) (GBs := fun _ => 0)
    (GBl := fun T => fusionGibbs 1 1 T) one_pos hT (by simp) (by simp)
    ⟨by norm_num, by norm_num⟩).2 ⟨by rw [hk], by rw [hk]; norm_num⟩

/-- Test 3: the hypotheses of `idealEutectic_existsUnique` hold together. -/
private theorem symmetric_existsUnique :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
      IsEutecticPoint (fun _ => 0) (fun T => fusionGibbs 1 1 T) (fun _ => 0)
        (fun T => fusionGibbs 1 1 T) 1 p.1 p.2 :=
  idealEutectic_existsUnique (R := 1) (TA := 1) (TB := 1) (ΔHA := 1) (ΔHB := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by simp) (fun _ _ => by simp)

/-- Test 2: the unique eutectic point of the symmetric system is `(1/(1 + ln 2), 1/2)`. -/
example (p : ℝ × ℝ) (hp : 0 < p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
      IsEutecticPoint (fun _ => 0) (fun T => fusionGibbs 1 1 T) (fun _ => 0)
        (fun T => fusionGibbs 1 1 T) 1 p.1 p.2) :
    p = (1 / (1 + Real.log 2), 1 / 2) := by
  obtain ⟨q, -, huniq⟩ := symmetric_existsUnique
  have hw : (1 / (1 + Real.log 2), (1 : ℝ) / 2) = q :=
    huniq _ ⟨one_div_pos.2 one_add_log_two_pos, ⟨by norm_num, by norm_num⟩,
      symmetric_isEutecticPoint⟩
  rw [huniq p hp, hw]

end Coelestis.PhaseTransformations.Test
