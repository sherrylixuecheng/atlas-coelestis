import CoelestisStatements.MaterialsResponse.DepletionApproximation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Depletion approximation: symmetric unit junction

With `q = N_A = N_D = ε = 1`, `x_p = x_n = 1`, `V_bi = 1` and `V = 0`, the triangular field
`E(x) = −(x + 1)` on `[−1, 0]`, `E(x) = x − 1` on `[0, 1]`, and the potential
`ψ = (x + 1)²/2` on `[−1, 0]`, `ψ = 1/2 + x − x²/2` on `[0, 1]`, satisfy every hypothesis of the
headline theorems together. Known answers: the width is `W(1) = 2 = x_p + x_n`, the peak field
is `√1 = 1`, equal to `|E(0)|`.
-/

set_option autoImplicit false

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse Filter Topology

/-- Witness field, written with `min`/`max` so that it is visibly continuous. -/
private noncomputable def witnessField (x : ℝ) : ℝ :=
  -(min x 0 + 1) + max x 0

/-- Witness potential. -/
private noncomputable def witnessPotential (x : ℝ) : ℝ :=
  (min x 0 + 1) ^ 2 / 2 + max x 0 - max x 0 ^ 2 / 2

private theorem continuous_min0 : Continuous (fun x : ℝ => min x 0) :=
  continuous_id.min continuous_const

private theorem continuous_max0 : Continuous (fun x : ℝ => max x 0) :=
  continuous_id.max continuous_const

/-- Non-vacuity: all hypotheses of `depletion_field_neutrality` and `depletion_width_maxField`
hold together for the symmetric unit junction. -/
example :
    (0 : ℝ) < 1 ∧
      ContinuousOn witnessField (Set.Icc (-1) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt witnessField (-(1 * 1) / 1) x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt witnessField (1 * 1 / 1) x) ∧
      witnessField (-1) = 0 ∧ witnessField 1 = 0 ∧
      ContinuousOn witnessPotential (Set.Icc (-1) 1) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt witnessPotential (-witnessField x) x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt witnessPotential (-witnessField x) x) ∧
      witnessPotential 1 - witnessPotential (-1) = 1 - 0 := by
  refine ⟨one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_min0.add continuous_const).neg.add continuous_max0).continuousOn
  · intro x hx
    have hEq : witnessField =ᶠ[𝓝 x] fun y => -(y + 1) := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      simp only [witnessField]
      rw [min_eq_left hy.le, max_eq_right hy.le]
      ring
    have hD : HasDerivAt (fun y : ℝ => -(y + 1)) (-1) x :=
      ((hasDerivAt_id' x).add_const 1).neg
    convert hD.congr_of_eventuallyEq hEq using 1
    norm_num
  · intro x hx
    have hEq : witnessField =ᶠ[𝓝 x] fun y => y - 1 := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      simp only [witnessField]
      rw [min_eq_right hy.le, max_eq_left hy.le]
      ring
    have hD : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
    convert hD.congr_of_eventuallyEq hEq using 1
    norm_num
  · norm_num [witnessField]
  · norm_num [witnessField]
  · exact ((((continuous_min0.add continuous_const).pow 2).div_const 2).add continuous_max0
      |>.sub ((continuous_max0.pow 2).div_const 2)).continuousOn
  · intro x hx
    have hEq : witnessPotential =ᶠ[𝓝 x] fun y => (y + 1) * (y + 1) / 2 := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      simp only [witnessPotential]
      rw [min_eq_left hy.le, max_eq_right hy.le]
      ring
    have hD := (((hasDerivAt_id' x).add_const 1).mul ((hasDerivAt_id' x).add_const 1)).div_const 2
    convert hD.congr_of_eventuallyEq hEq using 1
    simp only [witnessField]
    rw [min_eq_left hx.2.le, max_eq_right hx.2.le]
    ring
  · intro x hx
    have hEq : witnessPotential =ᶠ[𝓝 x] fun y => 1 / 2 + y - y * y / 2 := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      simp only [witnessPotential]
      rw [min_eq_right hy.le, max_eq_left hy.le]
      ring
    have hD := (((hasDerivAt_id' x).const_add (1 / 2)).sub
      (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2))
    convert hD.congr_of_eventuallyEq hEq using 1
    simp only [witnessField]
    rw [min_eq_right hx.1.le, max_eq_left hx.1.le]
    ring
  · norm_num [witnessPotential]

/-- Known answer: the symmetric unit junction at `U = 1` has width `2`. -/
example : depletionWidth 1 1 1 1 1 = 2 := by
  have h : (2 : ℝ) * 1 * 1 * (1 + 1) / (1 * 1 * 1) = 2 ^ 2 := by norm_num
  simp only [depletionWidth]
  rw [h]
  exact Real.sqrt_sq (by norm_num)

/-- Known answer: its peak field is `1`, matching `|E(0)| = |−(0 + 1)| = 1`. -/
example : depletionMaxField 1 1 1 1 1 = 1 ∧ |witnessField 0| = 1 := by
  refine ⟨?_, ?_⟩
  · have h : (2 : ℝ) * 1 * 1 * 1 * 1 / (1 * (1 + 1)) = 1 := by norm_num
    simp only [depletionMaxField]
    rw [h, Real.sqrt_one]
  · norm_num [witnessField]

end CoelestisTest.MaterialsResponse
