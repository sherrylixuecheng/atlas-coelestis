import Coelestis.Environmental.PolyproticSpeciation

set_option autoImplicit false

namespace Coelestis.Environmental

/-- Phosphoric-acid-like constants with `K₁ > K₂ > K₃ > 0` (illustrative values, not data). -/
private noncomputable def testK : ℕ → ℝ := fun j => if j = 1 then 4 else if j = 2 then 1 else 1 / 4

/-! Non-vacuity: the hypotheses of the headline theorems hold together for a triprotic acid. -/

example : ∀ j ∈ Finset.Icc 1 3, 0 < testK j := by
  intro j _
  unfold testK
  split_ifs <;> norm_num

example : ∃! hs : ℝ, 0 < hs ∧
    ∀ h : ℝ, 0 < h → speciesFraction 3 testK h 1 ≤ speciesFraction 3 testK hs 1 :=
  speciesFraction_interior_unique_max
    (fun j _ => by unfold testK; split_ifs <;> norm_num) (by norm_num) (by norm_num)

/-- The ordering `K₁ > K₂ > K₃` does not rescue the rule `h² = K₁K₂` for `n = 3`. -/
example : ¬ ∀ h : ℝ, 0 < h →
    speciesFraction 3 testK h 1 ≤ speciesFraction 3 testK (Real.sqrt (testK 1 * testK 2)) 1 :=
  triprotic_not_max_at_geometric_mean (fun j _ => by unfold testK; split_ifs <;> norm_num)

/-! Known answers. -/

/-- With `K₁ = K₂ = 1` and `h = 1` the three diprotic fractions are equal: `α₁ = 1/3`. -/
example : speciesFraction 2 (fun _ => 1) 1 1 = 1 / 3 := by
  norm_num [speciesFraction, speciationDenom, speciesWeight, cumDissoc, Finset.sum_range_succ]

/-- The stationarity polynomial of the diprotic middle species is `K₁K₂ − h²`. -/
example (h : ℝ) : speciationStationary 2 testK 1 h = 4 - h ^ 2 := by
  have hβ1 : cumDissoc testK 1 = 4 := by
    have e := cumDissoc_succ testK 0
    rw [cumDissoc_zero, one_mul] at e
    exact e.trans (by simp [testK])
  have hβ2 : cumDissoc testK 2 = 4 := by
    have e := cumDissoc_succ testK 1
    rw [hβ1] at e
    exact e.trans (by simp [testK])
  simp only [speciationStationary, speciesWeight, Finset.sum_range_succ, Finset.sum_range_zero,
    cumDissoc_zero, hβ1, hβ2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

end Coelestis.Environmental
