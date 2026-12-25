import Coelestis.Embedding.OniomError

/-! # Sharp two-geometry ONIOM bound
Unequal model errors have opposite signs at the two endpoints. -/
namespace CoelestisTest.Embedding

open Coelestis.Embedding FQChem.Multiscale

example :
    |(layered id (fun _ ↦ 0) (fun _ ↦ 0) 2 - layered id (fun _ ↦ 0) (fun _ ↦ 0) (-1)) -
      ((fun _ : ℝ ↦ (0 : ℝ)) 2 - (fun _ : ℝ ↦ (0 : ℝ)) (-1))| ≤ 1 + 2 :=
  oniom_relative_error_bound (fun _ ↦ 0) id (fun _ ↦ 0) (fun _ ↦ 0)
    (-1) 2 1 2 (by norm_num) (by norm_num)

example : |layered id (fun _ ↦ 0) (fun _ ↦ 0) 2 -
    layered id (fun _ ↦ 0) (fun _ ↦ 0) (-1)| = 3 := by
  norm_num [layered]

/-! EM-13: distinct, nonzero model-level energies. Full system: high level `x²`, low level
`x² + 3x + 1`. Model system: high level `2x`, low level `5x + 9/10`. Each low-level error
(`3x + 1` and `3x + 9/10`) is large and geometry dependent, but their discrepancy is the
constant `1/10`, so the ONIOM relative energy between `x = 0` and `y = 1` is within `1/5`. -/

/-- Pointwise identity: the ONIOM error at `x = 1` is the discrepancy `1/10`. -/
example : layered (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x) (fun x ↦ 5 * x + 9 / 10) 1 -
    (fun x : ℝ ↦ x ^ 2) 1 = 1 / 10 := by
  have h := oniom_error_identity (fun x : ℝ ↦ x ^ 2) (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x)
    (fun x ↦ 5 * x + 9 / 10) 1
  simp only at h ⊢
  rw [h]
  norm_num

/-- The relative-energy bound with nonzero model corrections. -/
example :
    |(layered (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x) (fun x ↦ 5 * x + 9 / 10) 1 -
        layered (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x) (fun x ↦ 5 * x + 9 / 10) 0) -
      ((fun x : ℝ ↦ x ^ 2) 1 - (fun x : ℝ ↦ x ^ 2) 0)| ≤ 1 / 10 + 1 / 10 :=
  oniom_relative_error_bound (fun x ↦ x ^ 2) (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x)
    (fun x ↦ 5 * x + 9 / 10) 0 1 (1 / 10) (1 / 10)
    (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])

/-! EM-13.3: the same full system with model low level `5x + 1`. Both low-level errors are
`3x + 1`, so two-layer ONIOM is exact at every geometry although each error is nonzero. -/
example : layered (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x) (fun x ↦ 5 * x + 1) 2 =
    (fun x : ℝ ↦ x ^ 2) 2 :=
  (layered_eq_fullHigh_iff (fun x : ℝ ↦ x ^ 2) (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x)
    (fun x ↦ 5 * x + 1) 2).mpr (by norm_num)

/-- EM-13.3, failing direction: with model low level `5x + 9/10` ONIOM is not exact. -/
example : layered (fun x ↦ x ^ 2 + 3 * x + 1) (fun x ↦ 2 * x) (fun x ↦ 5 * x + 9 / 10) 2 ≠
    (fun x : ℝ ↦ x ^ 2) 2 := by
  rw [Ne, layered_eq_fullHigh_iff (fun x : ℝ ↦ x ^ 2) (fun x ↦ x ^ 2 + 3 * x + 1)
    (fun x ↦ 2 * x) (fun x ↦ 5 * x + 9 / 10) 2]
  norm_num

/-! Three layers (`n = 2`): levels low/medium/high are `0, 1, 2`, systems real/intermediate/
small are `0, 1, 2`. Table: `E 0 0 = 10` (low, R), `E 1 1 = 7` (medium, IM),
`E 2 2 = 5` (high, SM), `E 0 1 = 4` (low, IM), `E 1 2 = 3` (medium, SM), and the high level on
the real system `E 2 0 = 14`, medium on real `E 1 0 = 12`. -/
noncomputable def threeLayerTable : ℕ → ℕ → ℝ := fun i j =>
  if i = 0 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 7 else if i = 2 ∧ j = 2 then 5
  else if i = 0 ∧ j = 1 then 4 else if i = 1 ∧ j = 2 then 3
  else if i = 2 ∧ j = 0 then 14 else if i = 1 ∧ j = 0 then 12 else 0

/-- The three-layer energy is `E_low(R) + E_med(IM) + E_high(SM) − E_low(IM) − E_med(SM)`
`= 10 + 7 + 5 − 4 − 3 = 15`. -/
example : oniomEnergy 2 threeLayerTable = 15 := by
  norm_num [oniomEnergy, Finset.sum_range_succ, threeLayerTable]

/-- EM-13.6 on the table: the error `15 − 14 = 1` is the sum of the layer transfer errors
`(7 − 4) − (12 − 10) = 1` and `(5 − 3) − (14 − 12) = 0`. -/
example : oniomEnergy 2 threeLayerTable - threeLayerTable 2 0 = 1 := by
  rw [oniomEnergy_error]
  norm_num [Finset.sum_range_succ, threeLayerTable]

/-- EM-13.5 on the two-layer table read from the functions of the first example. -/
example : oniomEnergy 1 threeLayerTable =
    layered (fun _ ↦ (10 : ℝ)) (fun _ ↦ 7) (fun _ ↦ 4) 0 :=
  oniomEnergy_one _ _ _ 0 threeLayerTable (by norm_num [threeLayerTable])
    (by norm_num [threeLayerTable]) (by norm_num [threeLayerTable])

/-- EM-13.7: the hypotheses hold together for three layers with identity model maps and
energies `y ↦ y`; the gradient is the identity plus two vanishing corrections. -/
example : HasFDerivAt (fun z : ℝ => oniomEnergy 2 fun _ _ => z)
    ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.id ℝ ℝ) +
      ∑ _i ∈ Finset.range 2, (ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ).comp
        (ContinuousLinearMap.id ℝ ℝ)) 1 :=
  hasFDerivAt_oniomEnergy (Y := fun _ => ℝ) 2 (fun _ _ y => y) (fun _ z => z) 1
    (fun _ _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    (fun _ _ => hasFDerivAt_id 1) (hasFDerivAt_id _) (fun _ _ => hasFDerivAt_id _)
    (fun _ _ => hasFDerivAt_id _)

/-- EM-13.4 gives a genuine failure of additivity. -/
example : ∃ fullHigh fullLow modelHigh modelLow : ℝ → ℝ,
    layered fullLow modelHigh modelLow 3 ≠ fullHigh 3 := by
  obtain ⟨a, b, c, d, h⟩ := exists_layered_ne_fullHigh
  exact ⟨a, b, c, d, h 3⟩

end CoelestisTest.Embedding
