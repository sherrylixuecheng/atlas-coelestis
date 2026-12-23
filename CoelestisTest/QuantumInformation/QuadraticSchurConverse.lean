import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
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

/-- An indefinite form `α = (1, -1)` with the isotropic line `C = D = span {(1, 1)}`:
the cross term vanishes, so the converse gives an unchanged quadratic value. -/
example :
    ∀ c ∈ Submodule.span ℚ {(![1, 1] : Fin 2 → ℚ)},
      ∀ u ∈ Submodule.span ℚ {(![1, 1] : Fin 2 → ℚ)},
        (∑ i, ![1, -1] i * (u i + c i) ^ 2) = ∑ i, ![(1 : ℚ), -1] i * (u i) ^ 2 := by
  apply (quadratic_schur_defect_iff (F := ℚ) (ι := Fin 2) (by norm_num) le_rfl ![1, -1]).mpr
  intro c hc u hu
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hc
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  ring
