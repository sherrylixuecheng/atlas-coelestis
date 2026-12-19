import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# KN-28 · Fast competitive binding with explicit occupancy dynamics

Two substrate concentrations are held fixed during the binding layer.
Their pseudo-first-order association rates a,b and dissociation rates
c,d are positive, and the two complexes share a fixed total enzyme pool.
The unique explicit steady occupancies agree with rapid-equilibrium
elimination. Deviations satisfy a strict quadratic dissipation identity.
This fixed-substrate layer does not prove convergence of the coupled
branching network.
-/
namespace Coelestis.Kinetics

/-- The two competitive complexes at fixed substrate have a unique physical
bound-state solution, with strictly positive free and bound concentrations. -/
theorem competitive_binding_equilibrium {a b c d Et : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hEt : 0 < Et) :
    let e := Et / (1 + a / c + b / d)
    0 < e ∧ 0 < a / c * e ∧ 0 < b / d * e ∧
    a * e = c * (a / c * e) ∧ b * e = d * (b / d * e) ∧
    e + a / c * e + b / d * e = Et ∧
    ∀ f x y : ℝ, a * f = c * x → b * f = d * y → f + x + y = Et →
      f = e ∧ x = a / c * e ∧ y = b / d * e := by
  dsimp only
  let D := 1 + a / c + b / d
  have hD : 0 < D := add_pos (add_pos one_pos (div_pos ha hc)) (div_pos hb hd)
  have he : 0 < Et / D := div_pos hEt hD
  refine ⟨he, mul_pos (div_pos ha hc) he, mul_pos (div_pos hb hd) he, ?_, ?_, ?_, ?_⟩
  · have hc₀ := hc.ne'
    field_simp
  · have hd₀ := hd.ne'
    field_simp
  · change Et / D + a / c * (Et / D) + b / d * (Et / D) = Et
    calc
      _ = D * (Et / D) := by dsimp [D]; ring
      _ = Et := by rw [mul_div_cancel₀ _ hD.ne']
  · intro f x y hx hy ht
    have hx' : x = a / c * f := by
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hc.ne').2 (by linarith)
    have hy' : y = b / d * f := by
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hd.ne').2 (by linarith)
    have hf : f = Et / D := by
      apply (eq_div_iff hD.ne').2
      dsimp [D]
      rw [hx', hy'] at ht
      linarith only [ht]
    exact ⟨hf, hx'.trans (by rw [hf]), hy'.trans (by rw [hf])⟩

/-- Strict dissipation of the squared deviations from binding equilibrium,
weighted by the two association rates. -/
theorem competitive_binding_dissipation {a b c d x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h : x ≠ 0 ∨ y ≠ 0) :
    2 * b * x * (-(a + c) * x - a * y) + 2 * a * y * (-b * x - (b + d) * y) =
      -(2 * a * b * (x + y) ^ 2 + 2 * b * c * x ^ 2 + 2 * a * d * y ^ 2) ∧
    2 * b * x * (-(a + c) * x - a * y) + 2 * a * y * (-b * x - (b + d) * y) < 0 := by
  have he :
      2 * b * x * (-(a + c) * x - a * y) + 2 * a * y * (-b * x - (b + d) * y) =
        -(2 * a * b * (x + y) ^ 2 + 2 * b * c * x ^ 2 + 2 * a * d * y ^ 2) := by ring
  refine ⟨he, ?_⟩
  rw [he]
  have hxy := mul_nonneg (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hb).le
    (sq_nonneg (x + y))
  have hx := mul_nonneg (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hb) hc).le (sq_nonneg x)
  have hy := mul_nonneg (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hd).le (sq_nonneg y)
  rcases h with h | h
  · have hx' := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hb) hc) (sq_pos_of_ne_zero h)
    linarith only [hxy, hx', hy]
  · have hy' := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) ha) hd) (sq_pos_of_ne_zero h)
    linarith only [hxy, hx, hy']

end Coelestis.Kinetics
