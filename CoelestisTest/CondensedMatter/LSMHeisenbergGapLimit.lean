import Coelestis.CondensedMatter.LSMHeisenbergGapLimit

/-! CD-09 · A concrete two-site orthogonal excitation at zero exchange. -/

set_option autoImplicit false
open scoped BigOperators

namespace CoelestisTest.CondensedMatter
open Coelestis.CondensedMatter

example : (0 : ℝ) ∈
    lsmOrthogonalExcitationCosts (n := 1) 0 (fun x => if x = (fun _ => false) then 1 else 0) := by
  classical
  let up : LSMSiteConfig 1 := fun _ => true
  let down : LSMSiteConfig 1 := fun _ => false
  have h : up ≠ down := by
    intro hEq
    have h0 := congrFun hEq (0 : Fin 2)
    simp [up, down] at h0
  change ∃ χ : LSMSiteConfig 1 → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
    (∑ σ, star (if σ = down then (1 : ℂ) else 0) * χ σ) = 0 ∧
    (0 : ℝ) = lsmHeisenbergRingEnergy 0 χ -
      lsmHeisenbergRingEnergy 0 (fun σ => if σ = down then 1 else 0)
  refine ⟨fun σ => if σ = up then 1 else 0, ?_, ?_, ?_⟩
  · simp only [apply_ite norm, norm_one, norm_zero, apply_ite (fun x : ℝ => x ^ 2),
      one_pow, zero_pow (by decide : 2 ≠ 0), Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · apply Finset.sum_eq_zero
    intro σ _
    by_cases hσ : σ = up
    · simp [hσ, h]
    · simp [hσ]
  · simp [lsmHeisenbergRingEnergy]

end CoelestisTest.CondensedMatter
