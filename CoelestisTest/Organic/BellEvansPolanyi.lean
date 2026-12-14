import Coelestis.Organic.BellEvansPolanyi

/-!
# Tests for OR-05 · Bell–Evans–Polanyi principle and Hammond postulate

1. **The hypotheses can hold together**: `λ = 1`, `ΔE = 1/2` satisfies `0 < λ`, `|ΔE| < λ`,
   and the endothermic hypotheses `0 < ΔE < λ`; `ΔE = −1/2` satisfies the exothermic ones.
2. **Known answer, thermoneutral**: `ΔE = 0` gives `x‡ = 1/2` and `E_a = λ/4` (here `λ = 1`:
   `E_a = 1/4`), and both wells are `1/4` at `x = 1/2`.
3. **Known answer, exothermic**: `λ = 1`, `ΔE = −1/2` gives `x‡ = 1/4`, `E_a = 1/16`, reverse
   barrier `E_a − ΔE = 9/16`.
4. **Known answer, endothermic**: `λ = 1`, `ΔE = 1/2` gives `x‡ = 3/4`, `E_a = 9/16`, reverse
   barrier `1/16`; the theorems' conclusions agree with these numbers.
-/

namespace Coelestis.Organic.Test

open ChemPaperLib.Electrochemistry.Marcus

/-- Non-vacuity of the endothermic and exothermic hypotheses. -/
example : (0 : ℝ) < 1 ∧ |(1 / 2 : ℝ)| < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    |(-1 / 2 : ℝ)| < 1 ∧ (-1 / 2 : ℝ) < 0 ∧ -(1 : ℝ) < -1 / 2 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩ <;>
    rw [abs_lt] <;> constructor <;> norm_num

/-- Thermoneutral: `x‡ = 1/2`, `E_a = λ/4 = 1/4`. -/
example : qTS (2 * 1) 0 1 0 = 1 / 2 ∧ marcusBarrier 1 0 = 1 / 4 := by
  norm_num [qTS, marcusBarrier]

/-- Thermoneutral, any `λ > 0`: the theorems give `x‡ = 1/2` and `E_a = λ/4`. -/
example (lam : ℝ) (hlam : 0 < lam) :
    qTS (2 * lam) 0 1 0 = 1 / 2 ∧ marcusBarrier lam 0 = lam / 4 :=
  ⟨bep_slope_zero hlam, (bep_expansion hlam 0).1⟩

/-- At the thermoneutral crossing both wells equal `λ/4`. -/
example : G_R (2 * 1) 0 (1 / 2) = 1 / 4 ∧ G_P (2 * 1) 1 0 (1 / 2) = 1 / 4 := by
  norm_num [G_R, G_P]

/-- Exothermic, `λ = 1`, `ΔE = −1/2`: `x‡ = 1/4`, `E_a = 1/16`, reverse barrier `9/16`. -/
example : qTS (2 * 1) 0 1 (-1 / 2) = 1 / 4 ∧ marcusBarrier 1 (-1 / 2) = 1 / 16 ∧
    marcusBarrier 1 (-1 / 2) - (-1 / 2) = 9 / 16 := by
  norm_num [qTS, marcusBarrier]

/-- Endothermic, `λ = 1`, `ΔE = 1/2`: `x‡ = 3/4`, `E_a = 9/16`, reverse barrier `1/16`. -/
example : qTS (2 * 1) 0 1 (1 / 2) = 3 / 4 ∧ marcusBarrier 1 (1 / 2) = 9 / 16 ∧
    marcusBarrier 1 (1 / 2) - 1 / 2 = 1 / 16 := by
  norm_num [qTS, marcusBarrier]

/-- The Hammond theorems apply to the concrete cases. -/
example : 1 / 2 < qTS (2 * 1) 0 1 (1 / 2) ∧ qTS (2 * 1) 0 1 (1 / 2) < 1 ∧
    marcusBarrier 1 (1 / 2) - 1 / 2 < marcusBarrier 1 (1 / 2) :=
  hammond_endothermic one_pos (by norm_num) (by norm_num)

example : 0 < qTS (2 * 1) 0 1 (-1 / 2) ∧ qTS (2 * 1) 0 1 (-1 / 2) < 1 / 2 ∧
    marcusBarrier 1 (-1 / 2) < marcusBarrier 1 (-1 / 2) - (-1 / 2) :=
  hammond_exothermic one_pos (by norm_num) (by norm_num)

/-- The crossing of the concrete endothermic case is in `(0, 1)`. -/
example : qTS (2 * 1) 0 1 (1 / 2) ∈ Set.Ioo 0 1 :=
  bep_qTS_mem_Ioo one_pos (by rw [abs_lt]; constructor <;> norm_num)

/-- The BEP slope at the endothermic point equals `x‡ = 3/4`. -/
example : HasDerivAt (marcusBarrier 1) (3 / 4) (1 / 2) := by
  have h := bep_hasDerivAt (lam := 1) one_pos (1 / 2)
  have hq : qTS (2 * 1) 0 1 (1 / 2) = 3 / 4 := by norm_num [qTS]
  rwa [hq] at h

end Coelestis.Organic.Test
