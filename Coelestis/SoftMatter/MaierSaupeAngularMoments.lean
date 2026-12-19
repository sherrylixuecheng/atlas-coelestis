import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Continuum Maier–Saupe orientational moments (PS-14)

For isotropic orientations the cosine of the polar angle is uniform on
[−1,1]. Integrating P₂ and its powers yields mean zero, variance 1/5 and
third central moment 2/35. These are the isotropic cumulants used in the
small-order expansion. Global coexistence and the transition jump are
outside this calculation.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- The first three isotropic orientational moments of P₂. -/
theorem maierSaupe_isotropic_moments :
    let p := fun x : ℝ => (3 * x ^ 2 - 1) / 2
    (∫ x in (-1 : ℝ)..1, p x / 2) = 0 ∧
    (∫ x in (-1 : ℝ)..1, p x ^ 2 / 2) = 1 / 5 ∧
    (∫ x in (-1 : ℝ)..1, p x ^ 3 / 2) = 2 / 35 := by
  dsimp
  have integrate (f F : ℝ → ℝ) (hf : Continuous f) (h : ∀ x, HasDerivAt F (f x) x) :
      (∫ x in (-1 : ℝ)..1, f x) = F 1 - F (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hf.intervalIntegrable _ _)
  constructor
  · rw [integrate _ (fun x => x ^ 3 / 4 - x / 4) (by fun_prop) (fun x => by
      exact ((((hasDerivAt_id x).pow 3).div_const 4).fun_sub
        ((hasDerivAt_id x).div_const 4)).congr_deriv (by dsimp; ring))]
    norm_num
  constructor
  · rw [integrate _ (fun x => 9 * x ^ 5 / 40 - x ^ 3 / 4 + x / 8) (by fun_prop)
      (fun x => by
        exact ((((((hasDerivAt_id x).pow 5).const_mul 9).div_const 40).fun_sub
          (((hasDerivAt_id x).pow 3).div_const 4)).fun_add
          ((hasDerivAt_id x).div_const 8)).congr_deriv (by dsimp; ring))]
    norm_num
  · rw [integrate _ (fun x => 27 * x ^ 7 / 112 - 27 * x ^ 5 / 80 + 3 * x ^ 3 / 16 - x / 16)
      (by fun_prop) (fun x => by
        exact (((((((hasDerivAt_id x).pow 7).const_mul 27).div_const 112).fun_sub
          ((((hasDerivAt_id x).pow 5).const_mul 27).div_const 80)).fun_add
          ((((hasDerivAt_id x).pow 3).const_mul 3).div_const 16)).fun_sub
          ((hasDerivAt_id x).div_const 16)).congr_deriv (by dsimp; ring))]
    norm_num

end Coelestis.SoftMatter
