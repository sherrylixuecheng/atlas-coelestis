import Coelestis.Electromagnetism.LienardPower

/-!
# Tests for the Liénard power (proposed extension of EL-13; not registered)

1. **The hypotheses of `lienard_power_of_invariance` hold together**: with `q = ε₀ = c = r = 1`,
   the candidate `P = lienardPower 1 1 1` satisfies the rest-frame anchor and the invariance
   hypothesis, at the subluminal velocity `v = 0.6 x̂`.
2. **Known answers** (`q = ε₀ = c = 1`, from the gap audit's `ka.py`):
   - `v = 0.6 x̂`: `γ = 5/4`, `γ⁶ = 15625/4096 ≈ 3.814697`, `γ⁴ = 625/256 ≈ 2.441406`;
   - `v ∥ a` (`a = x̂`): the four-acceleration computed from its components gives
     `A·A − (A⁰)² = (625/256)² − (375/256)² = 15625/4096`, and the 3-vector formula computed from its
     definition gives `P = (15625/4096)/(6π) ≈ 0.20237598`; the two forms agree;
   - `v ⊥ a` (`a = ŷ`): `A·A − (A⁰)² = γ⁴ = 625/256` from the components, and
     `P = (625/256)/(6π) ≈ 0.12952062`;
   - `v = 0` reduces to Larmor: `P = 1/(6π)` for a unit acceleration.
3. **Consistency of the four-acceleration**: it is Minkowski-orthogonal to the four-velocity
   `U = γ (c, v)`, `γ v·A − γ c A⁰ = 0`.
-/

namespace Coelestis.Electromagnetism.LienardPowerTest

open Coelestis.Electromagnetism Real Matrix
open scoped InnerProductSpace

/-- The unit coordinate vectors of Euclidean 3-space. -/
private noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

/-- The test velocity `v = 0.6 x̂`. -/
private noncomputable abbrev v₀ : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • e 0

private lemma norm_v₀ : ‖v₀‖ = 3 / 5 := by
  rw [v₀, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]

private lemma v₀_lt : ‖v₀‖ < 1 := by rw [norm_v₀]; norm_num

/-- `γ(0.6 c) = 5/4`. -/
private lemma gamma_v₀ : lienardGamma 1 v₀ = 5 / 4 := by
  rw [lienardGamma, norm_v₀,
    show (1 : ℝ) - (3 / 5) ^ 2 / 1 ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Test 1: the hypotheses of `lienard_power_of_invariance` hold together. -/
example :
    (0 : ℝ) < 1 ∧
      (∀ a, lienardPower 1 1 1 0 a = larmorPower 1 1 1 1 a) ∧
      (∀ v a v' a', ‖v‖ < 1 → ‖v'‖ < 1 →
        fourAccelSq 1 v a = fourAccelSq 1 v' a' →
          lienardPower 1 1 1 v a = lienardPower 1 1 1 v' a') ∧
      ‖v₀‖ < 1 := by
  refine ⟨one_pos, fun a => lienardPower_zero_velocity one_pos one_pos one_pos a, ?_, v₀_lt⟩
  intro v a v' a' hv hv' hsq
  rw [lienardPower_eq_fourAccelSq 1 1 one_pos hv, lienardPower_eq_fourAccelSq 1 1 one_pos hv', hsq]

/-- Known answer: `γ⁶ = 15625/4096` and `γ⁴ = 625/256` at `v = 0.6 c`. -/
example : lienardGamma 1 v₀ ^ 6 = 15625 / 4096 ∧ lienardGamma 1 v₀ ^ 4 = 625 / 256 := by
  rw [gamma_v₀]; norm_num

/-- `v₀ · x̂ = 3/5`. -/
private lemma inner_v₀_e0 : ⟪v₀, e 0⟫_ℝ = 3 / 5 := by
  rw [v₀, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e]; norm_num

/-- `v₀ · ŷ = 0`. -/
private lemma inner_v₀_e1 : ⟪v₀, e 1⟫_ℝ = 0 := by
  rw [v₀, real_inner_smul_left]
  simp [e, EuclideanSpace.inner_single_left]

/-- Known answer, four-acceleration form, `a = x̂`: computed from the components,
`A·A − (A⁰)² = 15625/4096`. -/
private lemma fourAccelSq_parallel : fourAccelSq 1 v₀ (e 0) = 15625 / 4096 := by
  unfold fourAccelSq fourAccelTime fourAccelSpace
  rw [gamma_v₀, inner_v₀_e0, v₀, smul_smul, ← add_smul, norm_smul, norm_e, mul_one,
    Real.norm_eq_abs, sq_abs]
  norm_num

/-- Known answer, 3-vector form, `a = x̂`: from the definition (`v × a = 0`),
`P = (15625/4096)/(6π)`. -/
private lemma lienardPower_parallel : lienardPower 1 1 1 v₀ (e 0) = 15625 / 4096 / (6 * π) := by
  have hcross : v₀.ofLp ⨯₃ (e 0).ofLp = 0 := by
    ext i
    fin_cases i <;> simp [v₀, e, crossProduct]
  rw [lienardPower, gamma_v₀, hcross, WithLp.toLp_zero, norm_zero, norm_e]
  ring

/-- The 3-vector and four-acceleration forms agree at `v = 0.6 x̂`, `a = x̂`. -/
example : lienardPower 1 1 1 v₀ (e 0) = 1 ^ 2 * fourAccelSq 1 v₀ (e 0) / (6 * π * 1 * 1 ^ 3) := by
  rw [lienardPower_parallel, fourAccelSq_parallel]
  ring

/-- Known answer, four-acceleration form, `a = ŷ ⊥ v`: `A·A − (A⁰)² = γ⁴ = 625/256`. -/
private lemma fourAccelSq_perp : fourAccelSq 1 v₀ (e 1) = 625 / 256 := by
  unfold fourAccelSq fourAccelTime fourAccelSpace
  rw [gamma_v₀, inner_v₀_e1]
  simp only [mul_zero, zero_div, zero_smul, add_zero, norm_smul, norm_e, mul_one,
    Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < (5 / 4) ^ 2)]
  norm_num

/-- `a = ŷ ⊥ v`: the transverse special case gives `P = (625/256)/(6π)`, and it agrees with the
four-acceleration form. -/
example : lienardPower 1 1 1 v₀ (e 1) = 625 / 256 / (6 * π) ∧
    lienardPower 1 1 1 v₀ (e 1) = 1 ^ 2 * fourAccelSq 1 v₀ (e 1) / (6 * π * 1 * 1 ^ 3) := by
  have h := lienardPower_of_inner_eq_zero 1 1 one_pos v₀_lt inner_v₀_e1
  rw [gamma_v₀, norm_e] at h
  refine ⟨by rw [h]; ring, by rw [h, fourAccelSq_perp]; ring⟩

/-- `v = 0` reduces to Larmor: a unit charge with unit acceleration radiates `1/(6π)`. -/
example : lienardPower 1 1 1 0 (e 0) = 1 / (6 * π) := by
  rw [lienardPower_zero_velocity one_pos one_pos one_pos, larmor_power one_pos one_pos one_pos,
    norm_e]
  ring

/-- The four-acceleration is Minkowski-orthogonal to the four-velocity `U = γ (c, v)`. -/
example {c : ℝ} {v a : EuclideanSpace ℝ (Fin 3)} (hc : 0 < c) (hv : ‖v‖ < c) :
    ⟪lienardGamma c v • v, fourAccelSpace c v a⟫_ℝ -
      (lienardGamma c v * c) * fourAccelTime c v a = 0 := by
  have hg := lienardGamma_sq_mul hc hv
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  unfold fourAccelSpace fourAccelTime
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  linear_combination (-(lienardGamma c v ^ 3 * ⟪v, a⟫_ℝ)) * hg +
    (-(lienardGamma c v ^ 5 * ⟪v, a⟫_ℝ)) * hcc

end Coelestis.Electromagnetism.LienardPowerTest
