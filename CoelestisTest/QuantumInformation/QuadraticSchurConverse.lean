import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Field.Rat
import Coelestis.QuantumInformation.QuadraticSchurConverse

open Coelestis.QuantumInformation

example :
    ∀ c ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)), ∀ u ∈ (⊤ : Submodule ℚ (Fin 2 → ℚ)),
      (∑ i, (u i + c i) ^ 2) = ∑ i, (u i) ^ 2 := by
  have h := (quadratic_schur_defect_iff (F := ℚ) (ι := Fin 2) (by norm_num)
    (C := ⊥) (D := ⊤) bot_le (fun _ => 1)).mpr
  simpa using h (by
    intro c hc u _
    have hz : c = 0 := by simpa using hc
    simp [hz])
