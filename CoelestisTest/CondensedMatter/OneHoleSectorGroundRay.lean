import Coelestis.CondensedMatter.OneHoleSectorGroundRay

open Coelestis.CondensedMatter
open scoped BigOperators

private def bond (i j : Bool) : ℝ := if i = j then 0 else 3

example :
    ∃ (k : ℝ) (p : Bool → ℝ), (∀ i, 0 < p i) ∧
      ∀ i, ∑ j, bond i j * p j = k * p i := by
  apply oneHole_positive_site_eigenvector
  · intro i j
    cases i <;> cases j <;> rfl
  · intro i j
    cases i <;> cases j <;> norm_num [bond]
  · intro i j
    by_cases h : i = j
    · subst j
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [bond, h])

example :
    ∑ τ : {s : oneHoleSpinConfig (true : Bool) // (∀ k, s k = true)},
      oneHoleSectorWeight bond
        (P := fun _ s => ∀ k, s k = true) ⟨false, ⟨fun _ => true, fun _ => rfl⟩⟩
        ⟨true, τ⟩ = 3 := by
  classical
  have h := oneHole_sector_weight_fiber bond (fun _ s => ∀ k, s k = true)
    (fun _ _ s hs k => hs _) ⟨false, ⟨fun _ => true, fun _ => rfl⟩⟩ true
  simpa [bond] using h
