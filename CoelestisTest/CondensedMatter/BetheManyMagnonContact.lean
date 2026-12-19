import Coelestis.CondensedMatter.BetheManyMagnonContact

open Coelestis.CondensedMatter

example :
    betheBulkWave (fun _ : Fin 2 => (1 : ℂ)) (fun _ => 1) (fun _ => 0) +
      betheBulkWave (fun _ : Fin 2 => (1 : ℂ)) (fun _ => 1)
        (Function.update (Function.update (fun _ => 0) 1 1) 0 1) =
      2 * betheBulkWave (fun _ : Fin 2 => (1 : ℂ)) (fun _ => 1)
        (Function.update (fun _ => 0) 1 1) := by
  exact bethe_many_magnon_contact (fun _ => 1) (by simp) (fun _ => 1) (fun _ => 0)
    0 1 (by decide) rfl (by intro σ; norm_num)
