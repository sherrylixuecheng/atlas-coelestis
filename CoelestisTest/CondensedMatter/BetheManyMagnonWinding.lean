import Coelestis.CondensedMatter.BetheManyMagnonWinding

/-! CD-04 · A nonzero alternating one-magnon state winds on an even ring. -/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example (x : Fin 1 → ℤ) :
    betheBulkWave (fun _ : Fin 1 => (-1 : ℂ)) (fun _ => 1) x =
    betheBulkWave (fun _ : Fin 1 => (-1 : ℂ)) (fun _ => 1) (betheWoundCoordinates 4 x) := by
  apply bethe_many_magnon_winding 4
  · intro i
    norm_num
  · intro σ
    norm_num

example : betheWoundCoordinates 7 (fun i : Fin 3 => (i.val : ℤ)) (Fin.last 2) = 7 := by
  simp [betheWoundCoordinates]

example : betheBulkWave (fun _ : Fin 1 => (-1 : ℂ)) (fun _ => 1) (fun _ => 1) = -1 := by
  letI : Unique (Equiv.Perm (Fin 1)) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  simp [betheBulkWave, betheBulkMonomial, Fin.prod_univ_one, Fintype.sum_unique]

end Coelestis.CondensedMatter
