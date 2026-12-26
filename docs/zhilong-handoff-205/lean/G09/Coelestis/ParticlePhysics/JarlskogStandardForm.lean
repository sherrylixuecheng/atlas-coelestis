import Coelestis.ParticlePhysics.JarlskogRealRephasing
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
  have hConj : conj (cexp (-I * (δ₁₃ : ℂ))) = cexp (I * (δ₁₃ : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hConj' : conj (cexp (I * (δ₁₃ : ℂ))) = cexp (-I * (δ₁₃ : ℂ)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hUnit : cexp (I * (δ₁₃ : ℂ)) * cexp (-I * (δ₁₃ : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    ring
  have hForm : jarlskogQuartet (standParamAsMatrix θ₁₂ θ₁₃ θ₂₃ δ₁₃) =
      ((Real.sin θ₁₂ * Real.cos θ₁₃ ^ 2 * Real.sin θ₂₃ * Real.sin θ₁₃ * Real.cos θ₁₂ *
          Real.cos θ₂₃ : ℝ) : ℂ) * cexp (I * (δ₁₃ : ℂ)) -
        ((Real.sin θ₁₂ ^ 2 * Real.cos θ₁₃ ^ 2 * Real.sin θ₂₃ ^ 2 * Real.sin θ₁₃ ^ 2 : ℝ) : ℂ) := by
    change ((Real.sin θ₁₂ : ℂ) * Real.cos θ₁₃) * ((Real.sin θ₂₃ : ℂ) * Real.cos θ₁₃) *
      conj ((Real.sin θ₁₃ : ℂ) * cexp (-I * (δ₁₃ : ℂ))) *
      conj ((Real.cos θ₁₂ : ℂ) * Real.cos θ₂₃ -
        (Real.sin θ₁₂ : ℂ) * Real.sin θ₁₃ * Real.sin θ₂₃ * cexp (I * (δ₁₃ : ℂ))) = _
    simp only [map_mul, map_sub, conj_ofReal]
    rw [hConj, hConj']
    push_cast
    linear_combination (-((Real.sin θ₁₂ : ℂ) ^ 2 * (Real.cos θ₁₃ : ℂ) ^ 2 *
      (Real.sin θ₂₃ : ℂ) ^ 2 * (Real.sin θ₁₃ : ℂ) ^ 2)) * hUnit
  have hExp : (cexp (I * (δ₁₃ : ℂ))).im = Real.sin δ₁₃ := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  rw [hForm, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, hExp]
  ring

/-- If the Jarlskog product is nonzero, no rephasing removes all phases. -/
theorem standParam_not_real_of_ne_zero (θ₁₂ θ₁₃ θ₂₃ δ₁₃ : ℝ)
    (hProduct : Real.cos θ₁₂ * Real.cos θ₁₃ ^ 2 * Real.cos θ₂₃ * Real.sin θ₁₂ * Real.sin θ₁₃ *
      Real.sin θ₂₃ * Real.sin δ₁₃ ≠ 0) :
    ¬ ∃ (α β : Fin 3 → ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ),
      standParamAsMatrix θ₁₂ θ₁₃ θ₂₃ δ₁₃ = rephase α β (O.map ((↑) : ℝ → ℂ)) := by
  rintro ⟨α, β, O, hReal⟩
  apply hProduct
  rw [← jarlskogQuartet_standParam_im, hReal]
  exact jarlskogQuartet_im_eq_zero α β O

private theorem conj_eq_norm_mul_exp (z : ℂ) :
    conj z = (‖z‖ : ℂ) * cexp (-(I * (arg z : ℂ))) := by
  have h := congrArg conj (Complex.norm_mul_exp_arg_mul_I z)
  rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I] at h
  rw [← h]
  congr 2
  ring

/-- Real plaquettes based at a nonvanishing row and column imply that all phases are removable. -/
theorem exists_rephase_real_of_real_plaquettes (V : Matrix (Fin 3) (Fin 3) ℂ)
    (hColumn : ∀ i, V i 0 ≠ 0) (hRow : ∀ j, V 0 j ≠ 0)
    (hPlaquette : ∀ i j, (V i j * V 0 0 * conj (V i 0) * conj (V 0 j)).im = 0) :
    ∃ α β : Fin 3 → ℝ, ∀ i j, (rephase α β V i j).im = 0 := by
  refine ⟨fun i => -arg (V i 0), fun j => arg (V 0 j) - arg (V 0 0), fun i j => ?_⟩
  have hPos : 0 < ‖V 0 0‖ * ‖V i 0‖ * ‖V 0 j‖ :=
    mul_pos (mul_pos (norm_pos_iff.mpr (hRow 0)) (norm_pos_iff.mpr (hColumn i)))
      (norm_pos_iff.mpr (hRow j))
  have hPhase : cexp (I * ((-arg (V i 0) - (arg (V 0 j) - arg (V 0 0)) : ℝ) : ℂ)) =
      cexp (arg (V 0 0) * I) * cexp (-(I * (arg (V i 0) : ℂ))) *
        cexp (-(I * (arg (V 0 j) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hScale : ((‖V 0 0‖ * ‖V i 0‖ * ‖V 0 j‖ : ℝ) : ℂ) *
      (cexp (I * ((-arg (V i 0) - (arg (V 0 j) - arg (V 0 0)) : ℝ) : ℂ)) * V i j) =
        V i j * V 0 0 * conj (V i 0) * conj (V 0 j) := by
    rw [hPhase, conj_eq_norm_mul_exp (V i 0), conj_eq_norm_mul_exp (V 0 j)]
    push_cast
    linear_combination (V i j * (‖V i 0‖ : ℂ) * cexp (-(I * (arg (V i 0) : ℂ))) *
      (‖V 0 j‖ : ℂ) * cexp (-(I * (arg (V 0 j) : ℂ)))) *
        Complex.norm_mul_exp_arg_mul_I (V 0 0)
  have hIm := congrArg Complex.im hScale
  rw [Complex.im_ofReal_mul, hPlaquette i j] at hIm
  exact (mul_eq_zero.mp hIm).resolve_left hPos.ne'

end Coelestis.ParticlePhysics
