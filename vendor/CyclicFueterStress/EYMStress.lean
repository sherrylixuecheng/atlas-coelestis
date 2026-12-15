import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real

namespace CFT.EYM

/-! ### A. 応力 -/

noncomputable def rho (g W W1 r : ℝ) : ℝ := (1 / (2 * g ^ 2)) * (((1 - W ^ 2) / r ^ 2) ^ 2 + 2 * (W1 / r) ^ 2)
noncomputable def pr (g W W1 r : ℝ) : ℝ :=
  (1 / g ^ 2) * ((1 / 2) * (((1 - W ^ 2) / r ^ 2) ^ 2 + 2 * (W1 / r) ^ 2) - ((1 - W ^ 2) / r ^ 2) ^ 2)
noncomputable def pT (g W W1 r : ℝ) : ℝ :=
  (1 / g ^ 2) * ((1 / 2) * (((1 - W ^ 2) / r ^ 2) ^ 2 + 2 * (W1 / r) ^ 2) - (W1 / r) ^ 2)

theorem ym_stress (g W W1 r : ℝ) (hg : g ≠ 0) (hr : r ≠ 0) :
    rho g W W1 r = (W1 ^ 2 / r ^ 2 + (1 - W ^ 2) ^ 2 / (2 * r ^ 4)) / g ^ 2 ∧
    pr g W W1 r = (W1 ^ 2 / r ^ 2 - (1 - W ^ 2) ^ 2 / (2 * r ^ 4)) / g ^ 2 ∧
    pT g W W1 r = (1 - W ^ 2) ^ 2 / (2 * r ^ 4) / g ^ 2 ∧
    -rho g W W1 r + pr g W W1 r + 2 * pT g W W1 r = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · simp only [rho, pr, pT]; field_simp; ring

theorem cap_stress (g l x : ℝ) (hg : g ≠ 0) (hl : l ≠ 0) (hx : sin x ≠ 0) :
    rho g (cos x) (-(sin x) / l) (l * sin x) = 3 / (2 * g ^ 2 * l ^ 4) ∧
    pr g (cos x) (-(sin x) / l) (l * sin x) = 1 / (2 * g ^ 2 * l ^ 4) ∧
    pT g (cos x) (-(sin x) / l) (l * sin x) = 1 / (2 * g ^ 2 * l ^ 4) := by
  have h1 : 1 - cos x ^ 2 = sin x ^ 2 := by rw [← sin_sq_add_cos_sq x]; ring
  refine ⟨?_, ?_, ?_⟩ <;> · simp only [rho, pr, pT]; rw [h1]; field_simp; ring

theorem neck_stress (g l : ℝ) (hg : g ≠ 0) (hl : l ≠ 0) :
    rho g 0 0 l = 1 / (2 * g ^ 2 * l ^ 4) ∧ pr g 0 0 l = -(1 / (2 * g ^ 2 * l ^ 4)) ∧
    pT g 0 0 l = 1 / (2 * g ^ 2 * l ^ 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> · simp only [rho, pr, pT]; field_simp; ring

end CFT.EYM
