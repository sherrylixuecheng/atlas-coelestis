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

end CoelestisTest.Embedding
