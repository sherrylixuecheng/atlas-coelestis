import Coelestis.SoftMatter.DLVO

/-!
# Tests for PS-09 · DLVO plate–plate potential

1. **The hypotheses can hold together** (the statements are not vacuous): with `A = 48π`, `κ = 1`
   one has `Z_c = e²`; `Z = e²/2` satisfies `0 < Z < Z_c` (no barrier) and `Z = 2e²` satisfies
   `Z > Z_c` (barrier), and `D = 2` with `Z = e²` satisfies the critical condition `κD = 2`.
2. **Known answers**:
   * `Z_c(48π, 1) = e²`, and directly from the definition, for `A = 48π`, `κ = 1`, `Z = e²`:
     `V(2) = −48π/(12π·4) + e² e^{−2} = −1 + 1 = 0`;
   * the derivative there, `A/(6πD³) − κZe^{−κD} = 48π/(48π) − e² e^{−2} = 0`;
   * for `Z = 2e²` the barrier value at `D = 2` is `V(2) = −1 + 2 = 1`.
-/

namespace Coelestis.SoftMatter.DLVOTest

open Real Coelestis.SoftMatter

private lemma exp2_mul_expneg2 : exp 2 * exp (-(1 * 2)) = 1 := by
  rw [← exp_add]; norm_num

/-- Known answer: `Z_c = e²` for `A = 48π`, `κ = 1`. -/
private theorem criticalZ_example : dlvoCriticalZ (48 * π) 1 = exp 2 := by
  unfold dlvoCriticalZ
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp

/-- Known answer: `V(2) = 0` at the critical prefactor, computed from the definition. -/
private theorem potential_critical_example : dlvoPotential (48 * π) (exp 2) 1 2 = 0 := by
  unfold dlvoPotential
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  rw [exp2_mul_expneg2]
  field_simp
  ring

/-- Known answer: `V(2) = 1` for `Z = 2e²`, computed from the definition. -/
private theorem potential_barrier_example : dlvoPotential (48 * π) (2 * exp 2) 1 2 = 1 := by
  unfold dlvoPotential
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  rw [mul_assoc 2, exp2_mul_expneg2]
  field_simp
  ring

/-- Known answer: the derivative formula gives `V'(2) = 0` at the critical prefactor. -/
private theorem deriv_critical_example : deriv (dlvoPotential (48 * π) (exp 2) 1) 2 = 0 := by
  rw [(dlvoPotential_hasDerivAt _ _ _ (by norm_num : (2 : ℝ) ≠ 0)).deriv]
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  rw [one_mul, exp2_mul_expneg2]
  field_simp
  ring

/-- Non-vacuity of `dlvo_critical_iff`: the right-hand side holds at `D = 2`, so the theorem
yields `V(2) = V'(2) = 0`, agreeing with the direct computations above. -/
example : dlvoPotential (48 * π) (exp 2) 1 2 = 0 ∧
    deriv (dlvoPotential (48 * π) (exp 2) 1) 2 = 0 :=
  (dlvo_critical_iff (by positivity) one_pos (by norm_num)).2
    ⟨by norm_num, criticalZ_example.symm⟩

/-- Non-vacuity of `dlvo_noBarrier_of_lt`: `Z = e²/2` lies strictly between `0` and `Z_c`. -/
example : ∀ D > 0, dlvoPotential (48 * π) (exp 2 / 2) 1 D < 0 :=
  dlvo_noBarrier_of_lt (by positivity) (by positivity) one_pos
    (by rw [criticalZ_example]; linarith [exp_pos 2])

/-- Non-vacuity of `dlvo_barrier_of_gt`: `Z = 2e² > Z_c`. -/
example : ∃ D > 0, 0 < dlvoPotential (48 * π) (2 * exp 2) 1 D :=
  dlvo_barrier_of_gt one_pos (by rw [criticalZ_example]; linarith [exp_pos 2])

/-- Non-vacuity of the asymptotic statements with `A = 48π`, `Z = κ = 1`. -/
example : ∃ D₀ > 0, ∀ D ≥ D₀, dlvoPotential (48 * π) 1 1 D < 0 :=
  dlvoPotential_neg_of_large 1 (by positivity) one_pos

-- ==== appended: R-PS09 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! Tests for PS-09.10–PS-09.13.
1. **Hypotheses can hold together:** `κ = 1`, `g = 1/2`, `x = 0` satisfy those of PS-09.10/11;
   the bound there reads `|2 log 3 − 2| ≤ 2`.
2. **Known answers:** `ψ_far(0) = 4g`; `Z = 64·1·(1/2)²/2 = 8` for `nkT = 1`, `g = 1/2`, `κ = 2`,
   so `weakOverlapEnergy 1 2 (1/2) 0 = 8`; for `g = 0` the EC-24 profile vanishes identically.
-/

/-- Non-vacuity: the hypotheses of PS-09.10 hold at `κ = 1`, `g = 1/2`, `x = 0`, and the bound
specializes to `|ψ(0) − 2| ≤ 2`. -/
private theorem farField_bound_witness :
    |Coelestis.Electrochemistry.planarPBPotential 1 (1 / 2) 0 - 2| ≤ 2 := by
  have h := planarPB_farField_bound (κ := 1) (g := 1 / 2) (x := 0) one_pos
    (by rw [abs_of_pos (by norm_num)]; norm_num) le_rfl
  have hf : gouyChapmanFarField 1 (1 / 2) 0 = 2 := by unfold gouyChapmanFarField; norm_num
  rw [hf] at h
  have hr : 4 * (1 / 2 : ℝ) ^ 2 * exp (-(2 * 1 * 0)) / (1 - |(1 / 2 : ℝ)|) = 2 := by
    rw [abs_of_pos (by norm_num)]; norm_num
  rwa [hr] at h

/-- Known answer: the far field at the wall is `4g`. -/
private theorem farField_zero (κ g : ℝ) : gouyChapmanFarField κ g 0 = 4 * g := by
  unfold gouyChapmanFarField; simp

/-- Known answer: `Z = 8` for `nkT = 1`, `κ = 2`, `g = 1/2`. -/
private theorem prefactor_example : weakOverlapPrefactor 1 2 (1 / 2) = 8 := by
  unfold weakOverlapPrefactor; norm_num

/-- Known answer: the weak-overlap energy at contact (`D = 0`) equals `Z = 8`. -/
private theorem weakOverlapEnergy_example : weakOverlapEnergy 1 2 (1 / 2) 0 = 8 := by
  rw [weakOverlapEnergy_eq 1 (1 / 2) 0 two_pos, prefactor_example]; simp

/-- Known answer: for `g = 0` the EC-24 profile is identically zero (uncharged wall). -/
private theorem planarPB_zero_wall (κ x : ℝ) :
    Coelestis.Electrochemistry.planarPBPotential κ 0 x = 0 := by
  simp [Coelestis.Electrochemistry.planarPBPotential]

/-- Known answer: with `C₆ = 0` and `g = 0` both energies vanish, so the composed DLVO potential is
zero at `D = 1`. -/
private theorem composed_zero_example :
    Coelestis.Intermolecular.halfSpaceEnergyPerArea 0 1 1 1 + weakOverlapEnergy 1 1 0 1 = 0 := by
  rw [← dlvoPotential_eq_halfSpace_add_weakOverlap 0 1 1 1 0 one_pos one_pos]
  simp [dlvoPotential, Coelestis.Intermolecular.hamakerConstant, weakOverlapPrefactor]

end Coelestis.SoftMatter.DLVOTest
