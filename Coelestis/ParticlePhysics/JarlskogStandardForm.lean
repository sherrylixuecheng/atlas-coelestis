import Coelestis.ParticlePhysics.JarlskogRealRephasing
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# PP-06 · Real plaquettes and rephasing

For a complex 3 × 3 matrix with nonzero first row and column, real anchored plaquettes
allow phases to be removed using the arguments of those entries. This does not cover
zero entries on the anchors. Standard-parameter formulas remain in JarlskogRealRephasing.

Draft author: Claude Opus 5.6. Unbuilt. Extracted from the Zhilong handoff.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex ComplexConjugate CKMMatrix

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
