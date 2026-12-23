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

end CoelestisTest.Embedding
