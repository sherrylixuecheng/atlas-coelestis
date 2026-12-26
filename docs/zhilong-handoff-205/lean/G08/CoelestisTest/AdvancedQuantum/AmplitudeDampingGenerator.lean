import Coelestis.AdvancedQuantum.AmplitudeDampingGenerator

/-! Tests for QA-24. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped ComplexOrder

/-- The uniqueness hypothesis is satisfied by the imported map itself. -/
example (γ t : ℝ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    CSD.LF6.dampingChannel γ t ρ₀ =
      CSD.LF6.dampingChannel γ t (CSD.LF6.dampingChannel γ 0 ρ₀) :=
  dampingChannel_unique γ (fun s => CSD.LF6.dampingChannel γ s ρ₀)
    (fun s i j => dampingChannel_hasDerivAt γ s ρ₀ i j) t

/-- Known answer: on the excited state the ground population grows at rate `γ`. -/
example (γ : ℝ) : dampingGenerator γ !![0, 0; 0, 1] 0 0 = γ := by
  simp [dampingGenerator, dampingLowering, Matrix.mul_apply, Fin.sum_univ_two]

/-- A slower coherence decay than `T₂ = 2 T₁` is not positive: `p = 1/4`, `c = 3/4`. -/
example : ¬ ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.PosSemidef →
    (coherenceMap (1 / 4) (3 / 4) ρ).PosSemidef := by
  intro h
  have := coherence_sq_le_of_positive (by norm_num) h
  norm_num at this

/-- The positivity hypothesis is satisfiable: `p = c = 1` is the identity map. -/
example (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) :
    (coherenceMap 1 1 ρ).PosSemidef := by
  have : coherenceMap 1 1 ρ = ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coherenceMap]
  rwa [this]

end Coelestis.AdvancedQuantum
