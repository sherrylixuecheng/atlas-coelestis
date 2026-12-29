import Coelestis.ParticlePhysics.JarlskogRealRephasing

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Tactic

/-!
# PP-06 · Real plaquettes and rephasing

For a complex 3 × 3 matrix with nonzero first row and column, real anchored plaquettes
allow phases to be removed using the arguments of those entries. This does not cover
zero entries on the anchors. Standard-parameter formulas remain in JarlskogRealRephasing.

Proof by GPT-6.2 Sol medium. Extracted from the Zhilong handoff.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex ComplexConjugate CKMMatrix

/-- Real plaquettes based at a nonvanishing row and column imply that all phases are removable. -/
theorem exists_rephase_real_of_real_plaquettes (V : Matrix (Fin 3) (Fin 3) ℂ)
    (hColumn : ∀ i, V i 0 ≠ 0) (hRow : ∀ j, V 0 j ≠ 0)
    (hPlaquette : ∀ i j, (V i j * V 0 0 * conj (V i 0) * conj (V 0 j)).im = 0) :
    ∃ α β : Fin 3 → ℝ, ∀ i j, (rephase α β V i j).im = 0 := by
  let α (i : Fin 3) := arg (V 0 0) - arg (V i 0)
  let β (j : Fin 3) := arg (V 0 j)
  have hConjPolar (z : ℂ) : conj z = (‖z‖ : ℂ) * exp (-(arg z : ℂ) * I) := by
    calc
      _ = conj ((‖z‖ : ℂ) * exp (arg z * I)) := congrArg conj (norm_mul_exp_arg_mul_I z).symm
      _ = _ := by rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, neg_mul]
  refine ⟨α, β, fun i j => ?_⟩
  let w : ℝ := ‖V 0 0‖ * ‖V i 0‖ * ‖V 0 j‖
  have hw : 0 < w :=
    mul_pos (mul_pos (norm_pos_iff.mpr (hColumn 0)) (norm_pos_iff.mpr (hColumn i)))
      (norm_pos_iff.mpr (hRow j))
  have hFactor :
      V i j * V 0 0 * conj (V i 0) * conj (V 0 j) = (w : ℂ) * rephase α β V i j := by
    calc
      _ = (w : ℂ) * (exp (arg (V 0 0) * I) * exp (-(arg (V i 0) : ℂ) * I) *
          exp (-(arg (V 0 j) : ℂ) * I) * V i j) := by
        dsimp [w]
        push_cast
        conv_lhs => rw [← norm_mul_exp_arg_mul_I (V 0 0), hConjPolar (V i 0), hConjPolar (V 0 j)]
        ring
      _ = _ := by
        rw [← exp_add, ← exp_add]
        change (w : ℂ) * (_ * V i j) = (w : ℂ) * (exp (I * ((α i - β j : ℝ) : ℂ)) * V i j)
        congr 3
        dsimp [α, β]
        push_cast
        ring
  have hi := hPlaquette i j
  rw [hFactor, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at hi
  exact (mul_eq_zero.mp hi).resolve_left hw.ne' 

end Coelestis.ParticlePhysics
