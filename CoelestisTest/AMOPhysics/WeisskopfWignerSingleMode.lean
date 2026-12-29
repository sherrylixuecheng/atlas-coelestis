import Coelestis.AMOPhysics.WeisskopfWignerSingleMode
import Mathlib.Tactic

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Complex Matrix

private noncomputable def oneModeState (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-(I * t)) * Complex.cos t, -I * (Complex.exp (-(I * t)) * Complex.sin t)]

-- A witness at cavity and atomic frequency 2 and coupling 1.
example : (∀ t, HasDerivAt oneModeState
      (-I • ((jcBlock 2 2 1 0).map Complex.ofReal *ᵥ oneModeState t)) t) ∧
    oneModeState 0 = ![1, 0] := by
  refine ⟨?_, by funext i; fin_cases i <;> simp [oneModeState]⟩
  intro t
  have hPhase := ((hasDerivAt_id' (t : ℂ)).const_mul I).neg.cexp
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h : HasDerivAt (fun x : ℝ => oneModeState x 0) _ t :=
      (hPhase.mul (Complex.hasDerivAt_cos (t : ℂ))).comp_ofReal
    refine h.congr_deriv ?_
    norm_num [oneModeState, jcBlock, mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · have h : HasDerivAt (fun x : ℝ => oneModeState x 1) _ t :=
      ((hPhase.mul (Complex.hasDerivAt_sin (t : ℂ))).const_mul (-I)).comp_ofReal
    refine h.congr_deriv ?_
    norm_num [oneModeState, jcBlock, mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul] <;> ring

-- The excited component vanishes at the first complete transfer independently of the theorem.
example : oneModeState (Real.pi / 2) 0 = 0 := by
  have hCos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  simp [oneModeState, hCos]

end Coelestis.AMOPhysics
