import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SF-11 · Two-step steady turnover and the kinetic Sabatier optimum

An irreversible single-site cycle alternates between empty and occupied sites.
The positive pseudo-first-order constants are `kA` and `kB`. The stationary
site balance fixes the occupied fraction and the product flux. With Arrhenius
waiting times and two oppositely sloped linear barriers the flux has a unique
maximum fixed by the slope-weighted waiting times. Reversibility, site
interactions and the microscopic origin of the scaling relations are excluded.
-/
namespace Coelestis.Surface

/-- The unique steady occupied fraction and its turnover frequency. -/
theorem sabatier_steady_turnover {kA kB : ℝ} (hA : 0 < kA) (hB : 0 < kB) :
    (∃! θ : ℝ, 0 < θ ∧ θ < 1 ∧ kA * (1 - θ) = kB * θ) ∧
    (∀ θ : ℝ, kA * (1 - θ) = kB * θ →
      θ = kA / (kA + kB) ∧ kB * θ = 1 / (1 / kA + 1 / kB)) := by
  have hSum := add_pos hA hB
  have hSolve (θ : ℝ) (hθ : kA * (1 - θ) = kB * θ) : θ = kA / (kA + kB) := by
    apply (eq_div_iff hSum.ne').2
    linarith only [hθ]
  refine ⟨⟨kA / (kA + kB), ⟨div_pos hA hSum, (div_lt_one hSum).2 (by linarith), ?_⟩,
    fun θ hθ => hSolve θ hθ.2.2⟩, ?_⟩
  · field_simp
    ring
  · intro θ hθ
    refine ⟨hSolve θ hθ, ?_⟩
    rw [hSolve θ hθ]
    have hWait := add_pos (one_div_pos.mpr hA) (one_div_pos.mpr hB)
    field_simp
    ring

/-- The slow-step approximation gives an upper bound on the cycle flux and
overestimates it by at most a factor of two. -/
theorem sabatier_bottleneck_bounds {kA kB : ℝ} (hA : 0 < kA) (hB : 0 < kB) :
    min kA kB / 2 ≤ 1 / (1 / kA + 1 / kB) ∧
      1 / (1 / kA + 1 / kB) ≤ min kA kB := by
  let m := min kA kB
  have hm : 0 < m := lt_min hA hB
  have hmA : m ≤ kA := min_le_left _ _
  have hmB : m ≤ kB := min_le_right _ _
  have hLow : 1 / m ≤ 1 / kA + 1 / kB := by
    rcases le_total kA kB with h | h
    · rw [show m = kA from min_eq_left h]
      linarith [one_div_pos.mpr hB]
    · rw [show m = kB from min_eq_right h]
      linarith [one_div_pos.mpr hA]
  have hHigh : 1 / kA + 1 / kB ≤ 2 / m := by
    rw [show 2 / m = 1 / m + 1 / m by ring]
    exact add_le_add (one_div_le_one_div_of_le hm hmA) (one_div_le_one_div_of_le hm hmB)
  have hWait := add_pos (one_div_pos.mpr hA) (one_div_pos.mpr hB)
  change m / 2 ≤ _ ∧ _ ≤ m
  constructor
  · have h := one_div_le_one_div_of_le hWait hHigh
    simpa only [one_div_div, one_mul] using h
  · have h := one_div_le_one_div_of_le (one_div_pos.mpr hm) hLow
    simpa only [one_div_one_div] using h

/-- For positive scaled slopes and positive waiting-time coefficients the optimum
is at the logarithmic ratio imposing equality of the slope-weighted waiting times. -/
theorem sabatier_kinetic_optimum {a b A B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    let x₀ := Real.log (b * B / (a * A)) / (a + b)
    ∀ x : ℝ, x ≠ x₀ →
      1 / (A * Real.exp (a * x) + B * Real.exp (-b * x)) <
        1 / (A * Real.exp (a * x₀) + B * Real.exp (-b * x₀)) := by
  dsimp only
  set x₀ := Real.log (b * B / (a * A)) / (a + b) with hx₀
  intro x hx
  have hSum := add_pos ha hb
  have hRatio := div_pos (mul_pos hb hB) (mul_pos ha hA)
  have hBalance : a * (A * Real.exp (a * x₀)) = b * (B * Real.exp (-b * x₀)) := by
    have hLog : (a + b) * x₀ = Real.log (b * B / (a * A)) := by
      rw [hx₀]
      field_simp
    have hProd : Real.exp (a * x₀) =
        (b * B / (a * A)) * Real.exp (-b * x₀) := by
      rw [← Real.exp_log hRatio, ← Real.exp_add, ← hLog]
      congr 1
      ring
    rw [hProd]
    have hAA : a * A ≠ 0 := (mul_pos ha hA).ne'
    field_simp
  let δ := x - x₀
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hx
  have hTermA := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (mul_ne_zero ha.ne' hδ))
    (mul_pos hA (Real.exp_pos (a * x₀)))
  have hTermB := mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr hb.ne') hδ))
    (mul_pos hB (Real.exp_pos (-b * x₀)))
  have hExpA : Real.exp (a * x) = Real.exp (a * x₀) * Real.exp (a * δ) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [δ]
    ring
  have hExpB : Real.exp (-b * x) = Real.exp (-b * x₀) * Real.exp (-b * δ) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [δ]
    ring
  apply one_div_lt_one_div_of_lt (add_pos (mul_pos hA (Real.exp_pos _))
    (mul_pos hB (Real.exp_pos _)))
  rw [hExpA, hExpB]
  nlinarith only [hTermA, hTermB, congrArg (· * δ) hBalance]

end Coelestis.Surface
