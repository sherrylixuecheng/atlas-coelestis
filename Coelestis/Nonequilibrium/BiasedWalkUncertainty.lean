import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# NE-37 · Biased continuous-time walk thermodynamic uncertainty relation

For a positive observation time and positive forward/backward rates with nonzero drift,
the one-current thermodynamic uncertainty inequality follows from the first term of the
log-ratio expansion at `x = (a − b)/(a + b)`. The homogeneous biased walk has mean current
`T(a − b)`, variance `T(a + b)`, and mean entropy production `T(a − b) log(a/b)`.
The theorem takes these moment and entropy formulas as the model inputs. It does not
construct a stochastic process or cover general Markov jump networks.
-/

namespace Coelestis.Nonequilibrium

set_option autoImplicit false

private theorem biasedWalkUncertainty_of_lt {a b T : ℝ} (hb : 0 < b)
    (hab : b < a) (hT : 0 < T) :
    (T * (a + b)) / (T * (a - b)) ^ 2 ≥
      2 / (T * (a - b) * Real.log (a / b)) := by
  have ha := hb.trans hab
  have hSum : 0 < a + b := add_pos ha hb
  have hDiff : 0 < a - b := sub_pos.mpr hab
  have hTiltNonneg : 0 ≤ (a - b) / (a + b) := (div_pos hDiff hSum).le
  have hTiltLt : (a - b) / (a + b) < 1 := (div_lt_one hSum).mpr (by linarith)
  have hRatio : (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) = a / b := by
    field_simp [hb.ne', hSum.ne']
    ring
  have hBound := Real.sum_range_le_log_div hTiltNonneg hTiltLt 1
  rw [hRatio] at hBound
  norm_num at hBound
  have hLog : 0 < Real.log (a / b) := Real.log_pos ((one_lt_div hb).mpr hab)
  have hCore : 2 * (a - b) ≤ (a + b) * Real.log (a / b) := by
    have h := (div_le_iff₀ hSum).mp hBound
    linarith [mul_comm (Real.log (a / b)) (a + b)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hScaled := mul_le_mul_of_nonneg_left hCore
    (show 0 ≤ T ^ 2 * (a - b) from mul_nonneg (sq_nonneg T) hDiff.le)
  convert hScaled using 1 <;> ring

theorem biasedWalkUncertainty {a b T : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hT : 0 < T) :
    (T * (a + b)) / (T * (a - b)) ^ 2 ≥
      2 / (T * (a - b) * Real.log (a / b)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hSwap := biasedWalkUncertainty_of_lt ha h hT
    have hSum : b + a = a + b := add_comm _ _
    have hVar : (T * (b - a)) ^ 2 = (T * (a - b)) ^ 2 := by ring
    have hEntropy : T * (b - a) * Real.log (b / a) =
        T * (a - b) * Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
      ring
    simpa only [hSum, hVar, hEntropy] using hSwap
  · exact biasedWalkUncertainty_of_lt hb h hT

end Coelestis.Nonequilibrium
