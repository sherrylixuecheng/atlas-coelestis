import Coelestis.AMOPhysics.BetheLambShift

open scoped BigOperators Interval

set_option autoImplicit false

namespace Coelestis.AMOPhysics

-- A single positive-gap channel can satisfy the prescribed Coulomb sum.
example : ∃ (gap weight : Fin 1 → ℝ),
    (∀ i, 0 < gap i) ∧ (0 < ∑ i, weight i) ∧
    (∑ i, weight i) = 4 * (1 : ℝ) ^ 2 * 1 ^ 4 * 1 / 2 ^ 3 := by
  refine ⟨fun _ => 2, fun _ => 1 / 2, ?_⟩
  norm_num [Fin.sum_univ_one]

-- Equal cutoff and gap give a nonzero exact correction while the leading log vanishes.
example : (∫ k in (0 : ℝ)..2, (2 : ℝ) / (2 + k)) = 2 * Real.log 2 := by
  have h := bethe_cutoff_integral (gap := 2) (cutoff := 2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Coelestis.AMOPhysics
