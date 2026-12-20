import Coelestis.CondensedMatter.TKNNFineMesh
import Mathlib.Data.ZMod.Basic

/-!
# CD-12 · Fine-mesh FHS link tests

The constant rank-one projector supplies a jointly satisfiable compact-mesh example.
A sign change at one site gives overlap `-1` without changing the projector.
-/

set_option autoImplicit false

open Matrix QM.Finite Coelestis.CondensedMatter

example :
    ∃ m : ℤ,
      latticeChernNumber (fun _ : ZMod 2 => (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 0 = m := by
  obtain ⟨δ, hδ, hMesh⟩ :=
    exists_meshRadius_gridHallConductance_quantized (K := ZMod 2) (n := Fin 1)
      (fun _ : Set.Icc (0 : ℝ) 1 => (1 : Matrix (Fin 1) (Fin 1) ℂ))
      continuous_const
  let u : ZMod 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => 1
  let sample : ZMod 2 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, by norm_num⟩
  obtain ⟨_, _, m, _, hm⟩ :=
    hMesh sample u 1 0 1 1 (by simp [u]) (by simp [u])
      (by simpa [sample] using hδ) (by simpa [sample] using hδ)
  exact ⟨m, hm⟩

example :
    overlapLink (fun k : ZMod 2 =>
      if k = 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ) else -1) 1 0 = -1 := by
  norm_num [overlapLink, Matrix.det_fin_one]

