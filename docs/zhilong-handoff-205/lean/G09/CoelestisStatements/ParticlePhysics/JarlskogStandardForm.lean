import CoelestisStatements.ParticlePhysics.JarlskogRealRephasing

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Tactic

/-!
# PP-06 · Jarlskog invariant of the standard form, and removable phases without zeros

* `jarlskogQuartet_standParam_im`: in Physlib's standard parameterization
  `Im(V_us V_cb V_ub* V_cs*) = c₁₂ c₁₃² c₂₃ s₁₂ s₁₃ s₂₃ sin δ₁₃`.
* `standParam_not_real_of_ne_zero`: if this product is nonzero, no quark rephasing makes the
  matrix real, so the phase `δ₁₃` is physical.
* `exists_rephase_real_of_real_plaquettes`: if the first row and column have no zero entry and all
  plaquettes `V_ij V_00 V_i0* V_0j*` are real, then a rephasing makes the matrix real.

Setting: complex `3 × 3` matrices with Physlib's index and sign conventions. Not covered in Lean:
equality of the nine quartets up to sign from unitarity, and matrices with zero entries.

Proof sketch: expand the quartet; for the last item rotate row `i` by `−arg V_i0` and column `j` by
`arg V_0j − arg V_00`, after which each entry is a positive multiple of its plaquette.

Catalogue id: PP-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex ComplexConjugate CKMMatrix

/-- Jarlskog invariant of the standard parameterization. -/
theorem jarlskogQuartet_standParam_im (θ₁₂ θ₁₃ θ₂₃ δ₁₃ : ℝ) :
    (jarlskogQuartet (standParamAsMatrix θ₁₂ θ₁₃ θ₂₃ δ₁₃)).im =
      Real.cos θ₁₂ * Real.cos θ₁₃ ^ 2 * Real.cos θ₂₃ * Real.sin θ₁₂ * Real.sin θ₁₃ *
        Real.sin θ₂₃ * Real.sin δ₁₃ := by
  sorry

/-- If the Jarlskog product is nonzero, no rephasing removes all phases. -/
theorem standParam_not_real_of_ne_zero (θ₁₂ θ₁₃ θ₂₃ δ₁₃ : ℝ)
    (hProduct : Real.cos θ₁₂ * Real.cos θ₁₃ ^ 2 * Real.cos θ₂₃ * Real.sin θ₁₂ * Real.sin θ₁₃ *
      Real.sin θ₂₃ * Real.sin δ₁₃ ≠ 0) :
    ¬ ∃ (α β : Fin 3 → ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ),
      standParamAsMatrix θ₁₂ θ₁₃ θ₂₃ δ₁₃ = rephase α β (O.map ((↑) : ℝ → ℂ)) := by
  sorry

/-- Real plaquettes based at a nonvanishing row and column imply that all phases are removable. -/
theorem exists_rephase_real_of_real_plaquettes (V : Matrix (Fin 3) (Fin 3) ℂ)
    (hColumn : ∀ i, V i 0 ≠ 0) (hRow : ∀ j, V 0 j ≠ 0)
    (hPlaquette : ∀ i j, (V i j * V 0 0 * conj (V i 0) * conj (V 0 j)).im = 0) :
    ∃ α β : Fin 3 → ℝ, ∀ i j, (rephase α β V i j).im = 0 := by
  sorry

end Coelestis.ParticlePhysics
