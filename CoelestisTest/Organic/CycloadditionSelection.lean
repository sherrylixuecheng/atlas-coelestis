import Coelestis.Organic.CycloadditionSelection
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Witnesses and known answers for the cycloaddition selection rules (OR-12)

The straight-line [2+2] path satisfies every hypothesis of `cycloaddition22_forced_crossing`
(with `β = β' = -1`). Known answers: `SA` is bonding (`β`) in the [2+2] reactant and
antibonding (`-β'`) in the product, and `AS` the reverse. The path is fed to the forced
crossing theorem, and the [4+2] gap theorem is evaluated at the midpoint with `β = β' = -1`.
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
private theorem path22_hyps :
    ContinuousOn (linearPath (reactant22 (-1)) (product22 (-1))) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Commute mirrorBisect22 (linearPath (reactant22 (-1)) (product22 (-1)) t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        Commute mirrorBetween22 (linearPath (reactant22 (-1)) (product22 (-1)) t)) ∧
      linearPath (reactant22 (-1)) (product22 (-1)) 0 = reactant22 (-1) ∧
      linearPath (reactant22 (-1)) (product22 (-1)) 1 = product22 (-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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

/-- The forced crossing theorem applied to the straight-line [2+2] path at `β = β' = -1`. -/
example : ∃ t ∈ Icc (0 : ℝ) 1, ∃ e : ℝ,
    linearPath (reactant22 (-1)) (product22 (-1)) t *ᵥ orbitalSA22 = e • orbitalSA22 ∧
      linearPath (reactant22 (-1)) (product22 (-1)) t *ᵥ orbitalAS22 = e • orbitalAS22 := by
  obtain ⟨hCont, hSym₁, hSym₂, h0, h1⟩ := path22_hyps
  exact cycloaddition22_forced_crossing (-1) (-1) (by norm_num) (by norm_num) _ hCont hSym₁ hSym₂
    h0 h1

/-- The [4+2] gap theorem at the midpoint of the straight-line path: no level crossing. -/
example : (linearPath (reactant42 (-1)) (product42 (-1)) (1 / 2)).det ≠ 0 :=
  (cycloaddition42_linear_path_gapped (-1) (-1) (by norm_num) (by norm_num) (1 / 2)
    ⟨by norm_num, by norm_num⟩).2.2

/-- The [4+2] gap theorem with unequal resonance integrals `β = −2`, `β' = −3` at `t = 1/3`. -/
example : (linearPath (reactant42 (-2)) (product42 (-3)) (1 / 3)).det ≠ 0 ∧
    Commute mirror42 (linearPath (reactant42 (-2)) (product42 (-3)) (1 / 3)) :=
  let h := cycloaddition42_linear_path_gapped (-2) (-3) (by norm_num) (by norm_num) (1 / 3)
    ⟨by norm_num, by norm_num⟩
  ⟨h.2.2, h.1⟩

/-- Known answer: the [2+2] orbitals at unequal `β = −2`, `β' = −3` along the straight path at
`t = 1/3`: `SA` has energy `(2/3)(−2) − (1/3)(−3) = −1/3`. -/
example : linearPath (reactant22 (-2)) (product22 (-3)) (1 / 3) *ᵥ orbitalSA22 =
    (-(1 / 3) : ℝ) • orbitalSA22 := by
  ext i
  fin_cases i <;>
    simp [linearPath, reactant22, product22, orbitalSA22, mulVec, dotProduct, Fin.sum_univ_four] <;>
    norm_num

end CoelestisTest.Organic
