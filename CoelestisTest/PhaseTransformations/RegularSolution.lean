import Coelestis.PhaseTransformations.RegularSolution

/-!
# Tests for PT-09 · Miscibility gap of the regular solution

1. **The hypotheses can hold together**: `Ω = 8`, `kT = 3` satisfy `0 < Ω`, `0 < kT`,
   `kT < Ω/2`, and `c = 1/4 ∈ (0, 1)`; `Ω = 2`, `kT = 1` is exactly critical.
2. **Known answer (spinodal)**: for `Ω = 8`, `kT = 3`, `1 − 2kT/Ω = 1/4`, so
   `c_s = (1 − 1/2)/2 = 1/4` and the spinodal set is `{1/4, 3/4}`; directly,
   `f''(1/4) = −16 + 3/(3/16) = 0`.
3. **Known answer (critical point)**: `f''(1/2) = −2Ω + 4kT`, zero at `kT = Ω/2`; for `Ω = 2` the
   spinodal set at `kT = 1` is `{1/2}`.
4. **Known answer (free energy)**: `f(1/2) = Ω/4 − kT ln 2`.
5. **Convexity**: `f` is convex for `Ω = 2, kT = 1` and not convex for `Ω = 8, kT = 3`.
6. **Binodal**: `c = 1/2` always satisfies `f'(1/2) = 0`; for `Ω = 8, kT = 3` a binodal
   composition `c_b ∈ (0, 1/2)` exists.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set

/-- Test 1: the hypotheses hold together. -/
example : (0 : ℝ) < 8 ∧ (0 : ℝ) < 3 ∧ (3 : ℝ) < 8 / 2 ∧ (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Test 2: `c_s = 1/4` for `Ω = 8`, `kT = 3`. -/
example : spinodalComposition 8 3 = 1 / 4 := by
  have h : √(1 - 2 * 3 / 8 : ℝ) = 1 / 2 := by
    rw [show (1 - 2 * 3 / 8 : ℝ) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [spinodalComposition, h]; norm_num

/-- Test 2: direct evaluation `f''(1/4) = 0` for `Ω = 8`, `kT = 3`. -/
example : deriv (deriv (regularSolutionFreeEnergy 8 3)) (1 / 4) = 0 := by
  rw [deriv_deriv_regularSolutionFreeEnergy 8 3 ⟨by norm_num, by norm_num⟩]; norm_num

/-- Test 2: the spinodal set for `Ω = 8`, `kT = 3` contains `1/4` and `3/4`. -/
example : (1 / 4 : ℝ) ∈
      {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy 8 3)) c = 0} ∧
    (3 / 4 : ℝ) ∈
      {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy 8 3)) c = 0} := by
  rw [regularSolution_spinodal_set_of_lt (by norm_num) (by norm_num) (by norm_num)]
  have h : spinodalComposition 8 3 = 1 / 4 := by
    have h : √(1 - 2 * 3 / 8 : ℝ) = 1 / 2 := by
      rw [show (1 - 2 * 3 / 8 : ℝ) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [spinodalComposition, h]; norm_num
  rw [h]
  constructor
  · simp
  · right; norm_num

/-- Test 3: `f''(1/2) = −2Ω + 4kT`. -/
example (Ω kT : ℝ) : deriv (deriv (regularSolutionFreeEnergy Ω kT)) (1 / 2) = -2 * Ω + 4 * kT := by
  rw [deriv_deriv_regularSolutionFreeEnergy Ω kT ⟨by norm_num, by norm_num⟩]; ring

/-- Test 3: the critical spinodal set for `Ω = 2` (so `kT = 1`) is `{1/2}`. -/
example : {c | c ∈ Ioo (0 : ℝ) 1 ∧ deriv (deriv (regularSolutionFreeEnergy 2 (2 / 2))) c = 0} =
    {1 / 2} :=
  regularSolution_spinodal_set_critical (by norm_num)

/-- Test 4: `f(1/2) = Ω/4 − kT ln 2`. -/
example (Ω kT : ℝ) : regularSolutionFreeEnergy Ω kT (1 / 2) = Ω / 4 - kT * log 2 := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [regularSolutionFreeEnergy, h, one_div, Real.log_inv]; ring

/-- Test 5: convex at `Ω = 2`, `kT = 1`. -/
example : ConvexOn ℝ (Ioo (0 : ℝ) 1) (regularSolutionFreeEnergy 2 1) :=
  (regularSolution_convexOn_iff (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Test 5: not convex at `Ω = 8`, `kT = 3`. -/
example : ¬ ConvexOn ℝ (Ioo (0 : ℝ) 1) (regularSolutionFreeEnergy 8 3) := fun h =>
  absurd ((regularSolution_convexOn_iff (by norm_num) (by norm_num)).mp h) (by norm_num)

/-- Test 6: `f'(1/2) = 0` for every `Ω` and `kT > 0`. -/
example (Ω kT : ℝ) (hkT : 0 < kT) : HasDerivAt (regularSolutionFreeEnergy Ω kT) 0 (1 / 2) :=
  (regularSolution_binodal_iff hkT ⟨by norm_num, by norm_num⟩).mpr (by norm_num)

/-- Test 6: a binodal composition exists for `Ω = 8`, `kT = 3`. -/
example : ∃ cb ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt (regularSolutionFreeEnergy 8 3) 0 cb := by
  obtain ⟨cb, hcb, hd, -⟩ := regularSolution_exists_binodal (Ω := 8) (kT := 3)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨cb, hcb, hd⟩

/-! ### Common-tangent construction (PT-09.13–PT-09.16)

7. **Hypotheses hold together / known answer**: two parabolic phases `g₁ = (y − 1/4)²`,
   `g₂ = (y − 3/4)²` have the supporting common tangent `L = 0`, so they coexist on
   `[1/4, 3/4]` and the equilibrium Gibbs energy at `x = 1/2` is `0`.
8. **Counterexample (why the supporting-line hypothesis is needed)**: add a third phase
   `g₃ = −1`. The chord is still tangent to `g₁` at `1/4` and to `g₂` at `3/4` (slope `0`), but
   the envelope at `1/2` is at most `−1 < 0`, so the two phases do not coexist.
-/

section CommonTangent

open OMAI.PhyslibBridge.Calphad Coelestis.PhaseTransformations

/-- Two parabolic phases. -/
noncomputable def commonTangentPairG : Fin 2 → ℝ → ℝ := ![fun y => (y - 1 / 4) ^ 2, fun y => (y - 3 / 4) ^ 2]

/-- The two parabolas plus a low-lying third phase. -/
noncomputable def commonTangentTripleG : Fin 3 → ℝ → ℝ :=
  ![fun y => (y - 1 / 4) ^ 2, fun y => (y - 3 / 4) ^ 2, fun _ => -1]

/-- Test 1: the parabolic pair coexists, `G(1/2) = 0`. -/
example : equilibriumGibbs commonTangentPairG (1 / 2) = 0 := by
  have hB : ∀ p y, y ∈ Icc (0 : ℝ) 1 → (0 : ℝ) ≤ commonTangentPairG p y := by
    intro p y _
    fin_cases p <;> simp [commonTangentPairG] <;> positivity
  have hLine : ∀ p y, y ∈ Icc (0 : ℝ) 1 →
      commonTangentPairG 0 (1 / 4) + (commonTangentPairG 1 (3 / 4) - commonTangentPairG 0 (1 / 4)) / (3 / 4 - 1 / 4) * (y - 1 / 4) ≤
        commonTangentPairG p y := by
    intro p y _
    fin_cases p <;> norm_num [commonTangentPairG] <;> positivity
  rw [equilibriumGibbs_eq_twoPhase_of_line_le hB (p₁ := 0) (p₂ := 1) (by norm_num) (by norm_num)
    (by norm_num) hLine (1 / 2) ⟨by norm_num, by norm_num⟩]
  norm_num [twoPhaseEnergy, commonTangentPairG]

/-- Test 2: tangency at both compositions without coexistence. -/
example : deriv (commonTangentTripleG 0) (1 / 4) = (commonTangentTripleG 1 (3 / 4) - commonTangentTripleG 0 (1 / 4)) / (3 / 4 - 1 / 4) ∧
    deriv (commonTangentTripleG 1) (3 / 4) = (commonTangentTripleG 1 (3 / 4) - commonTangentTripleG 0 (1 / 4)) / (3 / 4 - 1 / 4) ∧
    ¬ ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4),
      equilibriumGibbs commonTangentTripleG x = twoPhaseEnergy (commonTangentTripleG 0) (commonTangentTripleG 1) x (1 / 4) (3 / 4) := by
  have hd₁ : deriv (fun y : ℝ => (y - 1 / 4) ^ 2) (1 / 4) = 0 := by
    rw [show (fun y : ℝ => (y - 1 / 4) ^ 2) = (fun x : ℝ => x - 1 / 4) ^ 2 from rfl,
      (((hasDerivAt_id' (1 / 4 : ℝ)).sub_const (1 / 4)).pow 2).deriv]; norm_num
  have hd₂ : deriv (fun y : ℝ => (y - 3 / 4) ^ 2) (3 / 4) = 0 := by
    rw [show (fun y : ℝ => (y - 3 / 4) ^ 2) = (fun x : ℝ => x - 3 / 4) ^ 2 from rfl,
      (((hasDerivAt_id' (3 / 4 : ℝ)).sub_const (3 / 4)).pow 2).deriv]; norm_num
  have hB : ∀ p y, y ∈ Icc (0 : ℝ) 1 → (-1 : ℝ) ≤ commonTangentTripleG p y := by
    intro p y _
    fin_cases p <;> simp [commonTangentTripleG] <;> nlinarith [sq_nonneg (y - 1 / 4), sq_nonneg (y - 3 / 4)]
  refine ⟨?_, ?_, fun hEnv => ?_⟩
  · show deriv (fun y : ℝ => (y - 1 / 4) ^ 2) (1 / 4) = _
    rw [hd₁]; norm_num [commonTangentTripleG]
  · show deriv (fun y : ℝ => (y - 3 / 4) ^ 2) (3 / 4) = _
    rw [hd₂]; norm_num [commonTangentTripleG]
  · have hle := equilibriumGibbs_le hB 2 (y := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hEnv (1 / 2) ⟨by norm_num, by norm_num⟩] at hle
    norm_num [twoPhaseEnergy, commonTangentTripleG] at hle

end CommonTangent

end Coelestis.PhaseTransformations.Test
