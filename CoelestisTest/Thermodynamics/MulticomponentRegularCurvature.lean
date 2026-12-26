import Coelestis.Thermodynamics.MulticomponentRegularCurvature

/-! TH-12 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

/-- Known answer: the equimolar binary has curvature `4 - 2 ω` along `(1, -1)`. -/
example (w : ℝ) : multiRegularCurvature (fun i j : Fin 2 => if i = j then 0 else w)
    (fun _ => 1 / 2) ![1, -1] = 4 - 2 * w := by
  norm_num [multiRegularCurvature, Fin.sum_univ_two] <;> ring

/-- Non-vacuity: a four-component solution with all pair parameters `2` has nonnegative
curvature at every interior composition. -/
example (x v : Fin 4 → ℝ) (hx : ∀ k, 0 < x k) (hxSum : ∑ k, x k = 1) (hvSum : ∑ k, v k = 0) :
    0 ≤ multiRegularCurvature (fun i j : Fin 4 => if i = j then 0 else 2) x v := by
  refine (multiRegularCurvature_nonneg_iff ?_ ?_ ?_).mpr ?_ x v hx hxSum hvSum
  · intro i j
    simp only [eq_comm]
  · intro i
    simp
  · intro i j
    split_ifs <;> norm_num
  · intro i j
    split_ifs <;> norm_num

end Coelestis.Thermodynamics
