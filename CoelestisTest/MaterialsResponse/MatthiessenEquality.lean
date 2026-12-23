import Coelestis.MaterialsResponse.MatthiessenEquality

/-! # Matthiessen equality: unit relaxation times, two mechanisms, three states. -/

set_option autoImplicit false

namespace CoelestisTest.MaterialsResponse

open Coelestis.MaterialsResponse

/-- Known answer: two unit relaxation times combine to one half. -/
example : matthiessenCombinedTime (fun _ : Fin 2 => (1 : ℝ)) = 1 / 2 := by
  norm_num [matthiessenCombinedTime]

/-- Known answer: three unit-weight states with unit relaxation time and `c = 2` give `6`. -/
example : matthiessenMechanismMobility 2 (fun _ : Fin 3 => (1 : ℝ))
    (fun _ (_ : Fin 2) => (1 : ℝ)) 0 = 6 := by
  norm_num [matthiessenMechanismMobility]

/-- Witness: equal unit rates factorize, so the rule holds exactly. -/
private theorem unit_rates_additive :
    1 / matthiessenMobility 1 (fun _ : Fin 3 => (1 : ℝ)) (fun _ (_ : Fin 2) => (1 : ℝ)) =
      ∑ i, 1 / matthiessenMechanismMobility 1 (fun _ : Fin 3 => (1 : ℝ))
        (fun _ (_ : Fin 2) => (1 : ℝ)) i :=
  matthiessen_eq_of_factorized 1 _ _ (fun _ => 1) (fun _ => 1) (fun _ _ => by norm_num)

/-- Witness: all hypotheses of the converse hold together, and it returns a constant ratio. -/
example : ∃ ratio : ℝ, ∀ k : Fin 3,
    (fun _ (_ : Fin 2) => (1 : ℝ)) k 0 = ratio * (fun _ (_ : Fin 2) => (1 : ℝ)) k 1 :=
  matthiessen_ratio_const_of_eq (w := fun _ : Fin 3 => (1 : ℝ))
    (tau := fun _ (_ : Fin 2) => (1 : ℝ)) one_pos (fun _ => one_pos) (fun _ _ => one_pos)
    unit_rates_additive

end CoelestisTest.MaterialsResponse
