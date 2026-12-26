import Coelestis.NuclearPhysics.MultiGroupPointKinetics

/-! NP-15 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.NuclearPhysics.Test

open Englib.Nuclear

/-- One group with `Λ = β = λ = 1`; at `ρ = 0` the roots are `0` and `-2`. -/
private def oneGroup : Delayed Unit where
  Λ := 1
  β _ := 1
  decay _ := 1
  Λ_pos := one_pos
  β_nonneg _ := zero_le_one
  decay_pos _ := one_pos

private theorem oneGroup_root_zero : oneGroup.inhour 0 = 0 := by
  norm_num [Delayed.inhour, oneGroup]

private theorem oneGroup_root_neg_two : oneGroup.inhour (-2) = 0 := by
  norm_num [Delayed.inhour, oneGroup]

-- Known answer: the biorthogonality relation 1 + 1/(1) * 1/(-1) = 0.
example : 1 + ∑ i, oneGroup.decay i / (0 + oneGroup.decay i) *
    (oneGroup.β i / (oneGroup.Λ * (-2 + oneGroup.decay i))) = 0 :=
  delayed_modes_biorthogonal oneGroup
    (oneGroup_root_zero.trans oneGroup_root_neg_two.symm) (by norm_num)
    (fun _ => by norm_num [oneGroup]) (fun _ => by norm_num [oneGroup])

-- Non-vacuity: the critical steady state n = C = 1 satisfies all hypotheses.
example : ∃ A : Option Unit → ℝ, ∀ t : ℝ, (1 : ℝ) =
    ∑ a, A a * Real.exp ((Option.elim a 0 (fun _ => -2) : ℝ) * t) := by
  obtain ⟨A, hA⟩ := delayed_general_solution oneGroup (ρ := 0)
    (fun a => Option.elim a 0 (fun _ => -2))
    (by
      intro a b h
      cases a <;> cases b <;> simp at h ⊢)
    (by
      intro a
      cases a
      · exact oneGroup_root_zero
      · exact oneGroup_root_neg_two)
    (by
      intro a i
      cases a <;> norm_num [oneGroup])
    (fun _ => 1) (fun _ _ => 1)
    (fun t => (hasDerivAt_const t (1 : ℝ)).congr_deriv
      (by norm_num [Delayed.total, oneGroup]))
    (fun _ t => (hasDerivAt_const t (1 : ℝ)).congr_deriv (by norm_num [oneGroup]))
  exact ⟨A, fun t => (hA t).1⟩

end Coelestis.NuclearPhysics.Test
