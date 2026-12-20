import Coelestis.Thermodynamics.KirchhoffIntegrated
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for the integrated Kirchhoff law (TH-19 extension)

Two species indexed by `Bool` with coefficients `+1` (product, `true`) and `−1` (reactant,
`false`), linear enthalpies `H = 5T` and `H = 2T`, so the heat capacities are `5` and `2` and
`Δ_rC_p = 3`.
-/

open Coelestis.Thermodynamics

/-- Known answer: `Δ_rC_p = 1·5 + (−1)·2 = 3`. -/
example : reactionHeatCapacity (fun i : Bool => if i then (5 : ℝ) else 2)
    (fun i => if i then 1 else -1) = 3 := by
  norm_num [reactionHeatCapacity, Fintype.sum_bool]

/-- Non-vacuity: linear species enthalpies satisfy `hSpecies` on every interval, and the
constant-heat-capacity law gives `Δ_rH(T₂) = Δ_rH(T₁) + 3 (T₂ − T₁)`. -/
example (T₁ T₂ : ℝ) :
    reactionEnthalpy (fun i : Bool => (if i then (5 : ℝ) else 2) * T₂)
        (fun i => if i then 1 else -1) =
      reactionEnthalpy (fun i : Bool => (if i then (5 : ℝ) else 2) * T₁)
          (fun i => if i then 1 else -1) + 3 * (T₂ - T₁) := by
  have h := kirchhoff_constant_cp (ι := Bool) (fun i => if i then 1 else -1)
    (fun i T => (if i then (5 : ℝ) else 2) * T) (fun i => if i then 5 else 2)
    (T₁ := T₁) (T₂ := T₂)
    (fun i T _ => ((hasDerivAt_id' T).const_mul (if i then (5 : ℝ) else 2)).congr_deriv
      (mul_one _))
  have hcp : reactionHeatCapacity (fun i : Bool => if i then (5 : ℝ) else 2)
      (fun i => if i then 1 else -1) = 3 := by
    norm_num [reactionHeatCapacity, Fintype.sum_bool]
  rw [hcp] at h
  exact h

/-- The differential law at a point, for the same two species. -/
example (T : ℝ) :
    HasDerivAt (fun t => reactionEnthalpy (fun i : Bool => (if i then (5 : ℝ) else 2) * t)
        (fun i => if i then 1 else -1))
      (reactionHeatCapacity (fun i : Bool => if i then (5 : ℝ) else 2)
        (fun i => if i then 1 else -1)) T :=
  reactionEnthalpy_hasDerivAt (ι := Bool) (fun i => if i then 1 else -1)
    (fun i t => (if i then (5 : ℝ) else 2) * t) (fun i _ => if i then 5 else 2) T
    (fun i => ((hasDerivAt_id' T).const_mul (if i then (5 : ℝ) else 2)).congr_deriv (mul_one _))
