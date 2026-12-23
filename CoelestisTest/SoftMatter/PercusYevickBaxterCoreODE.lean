import Coelestis.SoftMatter.PercusYevickBaxterCoreODE

set_option autoImplicit false
namespace CoelestisTest.SoftMatter
open Coelestis.SoftMatter

-- At zero packing fraction the reduced equation is q'(r) = r.
example :
    ∃ q : ℝ → ℝ, Continuous q ∧ q 1 = 0 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt q (r - 12 * (0 : ℝ) * (∫ x in (0 : ℝ)..1, (r - x) * q x)) r) ∧
      q 0 = -(1 / 2) := by
  let q := fun r : ℝ => (r ^ 2 - 1) / 2
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hEnd : q 1 = 0 := by norm_num [q]
  have hEq (r : ℝ) (_ : r ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt q (r - 12 * (0 : ℝ) * (∫ x in (0 : ℝ)..1, (r - x) * q x)) r := by
    convert (((hasDerivAt_id' r).pow 2).sub_const 1).div_const 2 using 1 <;>
      norm_num [q] <;> ring
  refine ⟨q, hq, hEnd, hEq, ?_⟩
  have h := percusYevick_baxter_factor_from_core_ode 0 zero_lt_one q hq hEnd hEq
    0 ⟨le_rfl, zero_le_one⟩
  norm_num [percusYevickBaxterFactor] at h ⊢ <;> exact h

/-- Packing fraction `η = 1/2`: the coefficients are `a = (1 + 2η)/(1 − η)² = 8` and
`b = −3η/(2(1 − η)²) = −3`. The quadratic factor `q(r) = 8(r² − 1)/2 − 3(r − 1)` satisfies the
reduced Baxter equation `q′(r) = r − 6 ∫₀¹ (r − x) q(x) dx` (by hand `∫₀¹ (r − x) q = −7r/6 + 1/2`,
so the right side is `8r − 3`), and the theorem returns the η-dependent coefficients. -/
private noncomputable def qHalf (r : ℝ) : ℝ := 8 * (r ^ 2 - 1) / 2 + -3 * (r - 1)

private theorem qHalf_integral (r : ℝ) :
    (∫ x in (0 : ℝ)..1, (r - x) * qHalf x) = -7 / 6 * r + 1 / 2 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x : ℝ => r * (4 / 3 * x ^ 3 - 3 / 2 * x ^ 2 - x) - (x ^ 4 - x ^ 3 - 1 / 2 * x ^ 2))
      ((r - x) * qHalf x) x := by
    intro x _
    have h := ((((hasDerivAt_pow 3 x).const_mul (4 / 3)).sub
      ((hasDerivAt_pow 2 x).const_mul (3 / 2))).sub (hasDerivAt_id x)).const_mul r |>.sub
      (((hasDerivAt_pow 4 x).sub (hasDerivAt_pow 3 x)).sub ((hasDerivAt_pow 2 x).const_mul (1 / 2)))
    convert h using 1 <;>
      first
        | (funext y; simp only [Pi.sub_apply, id_eq]; try ring)
        | (simp only [qHalf, id_eq]; norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (by apply Continuous.intervalIntegrable; unfold qHalf; fun_prop)]
  ring

example : ∀ r ∈ Set.Icc (0 : ℝ) 1,
    qHalf r = percusYevickBaxterFactor ((1 + 2 * (1 / 2 : ℝ)) / (1 - 1 / 2) ^ 2)
      (-(3 * (1 / 2 : ℝ)) / (2 * (1 - 1 / 2) ^ 2)) r := by
  refine percusYevick_baxter_factor_from_core_ode (1 / 2) (by norm_num) qHalf
    (by unfold qHalf; fun_prop) (by norm_num [qHalf]) fun r _ => ?_
  rw [qHalf_integral]
  have h := ((((hasDerivAt_pow 2 r).sub_const 1).const_mul 8).div_const 2).add
    (((hasDerivAt_id r).sub_const 1).const_mul (-3))
  convert h using 1
  · funext x; simp [qHalf]
  · all_goals (try simp only [id_eq])
    all_goals (try norm_num)
    all_goals (try ring)

end CoelestisTest.SoftMatter
