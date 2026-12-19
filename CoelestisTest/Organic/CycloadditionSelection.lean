import Coelestis.Organic.CycloadditionSelection
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Witnesses and known answers for the cycloaddition selection rules

The straight-line [2+2] path satisfies every hypothesis of `cycloaddition22_forced_crossing`
(with `β = β' = -1`). Known answers: `SA` is bonding (`β`) in the [2+2] reactant and
antibonding (`-β'`) in the product, and `AS` the reverse.
-/

set_option autoImplicit false

namespace CoelestisTest.Organic

open Coelestis.Organic Matrix Set

/-- Known answer: `SA` is the bonding combination `π_A - π_B` of the two ethylenes. -/
example (β : ℝ) : reactant22 β *ᵥ orbitalSA22 = β • orbitalSA22 := by
  ext i; fin_cases i <;> simp [reactant22, orbitalSA22, mulVec, dotProduct, Fin.sum_univ_four]

/-- Known answer: `SA` is antibonding (`-β'`) in cyclobutane. -/
example (β' : ℝ) : product22 β' *ᵥ orbitalSA22 = (-β') • orbitalSA22 := by
  ext i; fin_cases i <;> simp [product22, orbitalSA22, mulVec, dotProduct, Fin.sum_univ_four]

/-- Known answer: `AS` is antibonding (`-β`) in the reactant. -/
example (β : ℝ) : reactant22 β *ᵥ orbitalAS22 = (-β) • orbitalAS22 := by
  ext i; fin_cases i <;> simp [reactant22, orbitalAS22, mulVec, dotProduct, Fin.sum_univ_four]

/-- Known answer: `AS` is bonding (`β'`) in cyclobutane. -/
example (β' : ℝ) : product22 β' *ᵥ orbitalAS22 = β' • orbitalAS22 := by
  ext i; fin_cases i <;> simp [product22, orbitalAS22, mulVec, dotProduct, Fin.sum_univ_four]

/-- Non-vacuity: the straight-line [2+2] path is continuous, keeps both mirrors and has the
required endpoints. -/
example :
    ∃ H : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      ContinuousOn H (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Commute mirrorBisect22 (H t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Commute mirrorBetween22 (H t)) ∧
      H 0 = reactant22 (-1) ∧ H 1 = product22 (-1) := by
  refine ⟨linearPath (reactant22 (-1)) (product22 (-1)), ?_, ?_, ?_, ?_, ?_⟩
  · unfold linearPath
    exact (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  · intro t _
    unfold Commute SemiconjBy
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearPath, mirrorBisect22, reactant22, product22, mul_apply, Fin.sum_univ_four]
  · intro t _
    unfold Commute SemiconjBy
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [linearPath, mirrorBetween22, reactant22, product22, mul_apply, Fin.sum_univ_four]
  · simp [linearPath]
  · simp [linearPath]

/-- Known answer: the [4+2] mirror is an involution. -/
example : mirror42 * mirror42 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror42, mul_apply, Fin.sum_univ_succ, one_apply]

end CoelestisTest.Organic
