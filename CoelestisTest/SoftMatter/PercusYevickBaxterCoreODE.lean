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

end CoelestisTest.SoftMatter
