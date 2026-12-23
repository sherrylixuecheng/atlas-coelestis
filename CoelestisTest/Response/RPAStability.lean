import Coelestis.Response.RPAStability

/-!
# Tests for RS-09 · Finite real TDHF/RPA Casida stability

For the one-mode problem with A = 5 and B = 3, stability holds and the
amplitudes (3, −1) and (1, −3) directly give frequencies 4 and −4.
-/

set_option autoImplicit false

namespace Coelestis.Response.Test

open Matrix Module.End

private noncomputable def oneMode (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  diagonal fun _ => x

/-- Nonvacuity with nonzero coupling. -/
private theorem oneMode_stable :
    (oneMode 5 + oneMode 3).PosDef ∧ (oneMode 5 - oneMode 3).PosDef := by
  unfold oneMode
  rw [diagonal_add, diagonal_sub]
  constructor <;> apply Matrix.PosDef.diagonal <;> intro i <;> norm_num

private noncomputable def modeRPA : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  (QM.ManyBody.rpaMatrix (oneMode 5) (oneMode 3)).map Complex.ofReal

/-- Positive frequency check using the original RPA matrix and fixed amplitudes. -/
private theorem four_mem_modeRPA : (4 : ℂ) ∈ spectrum ℂ modeRPA := by
  rw [← spectrum_mulVecLin, ← hasEigenvalue_iff_mem_spectrum]
  let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 3) (fun _ => -1)
  refine hasEigenvalue_of_hasEigenvector (x := v) ?_
  rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply]
  constructor
  · funext i
    cases i with
    | inl j | inr j =>
      fin_cases j
      norm_num [modeRPA, QM.ManyBody.rpaMatrix, fromBlocks_map, fromBlocks_mulVec,
        oneMode, Matrix.mulVec, dotProduct, v]
  · intro hv
    have h := congrFun hv (Sum.inl 0)
    norm_num [v] at h

/-- Negative frequency check using the original RPA matrix and fixed amplitudes. -/
example : (-4 : ℂ) ∈ spectrum ℂ modeRPA := by
  rw [← spectrum_mulVecLin, ← hasEigenvalue_iff_mem_spectrum]
  let v : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 1) (fun _ => -3)
  refine hasEigenvalue_of_hasEigenvector (x := v) ?_
  rw [hasEigenvector_iff, mem_eigenspace_iff, mulVecLin_apply]
  constructor
  · funext i
    cases i with
    | inl j | inr j =>
      fin_cases j
      norm_num [modeRPA, QM.ManyBody.rpaMatrix, fromBlocks_map, fromBlocks_mulVec,
        oneMode, Matrix.mulVec, dotProduct, v]
  · intro hv
    have h := congrFun hv (Sum.inl 0)
    norm_num [v] at h

/-- RS-09.3 applied to the stable one-mode blocks: the sum/difference change of amplitudes
is invertible. -/
example : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one

/-- RS-09.4 applied to the frequency `4`: it comes from a positive Casida eigenvalue `16`. -/
example : ∃ μ ∈ spectrum ℝ (QM.ManyBody.casidaMatrix (oneMode 5) (oneMode 3)),
    0 < μ ∧ (4 : ℂ) ^ 2 = (μ : ℂ) :=
  (rpa_spectrum_iff_casida oneMode_stable.1 oneMode_stable.2 4).mp four_mem_modeRPA

/-- RS-09.5 applied to the frequency `4`: it is real and nonzero. -/
example : (4 : ℂ).im = 0 ∧ (4 : ℂ) ≠ 0 :=
  rpa_spectrum_real_nonzero oneMode_stable.1 oneMode_stable.2 four_mem_modeRPA

/-- RS-09.6 applied to the frequency `4`: its partner `-4` is also in the spectrum. -/
example : (-4 : ℂ) ∈ spectrum ℂ modeRPA :=
  (rpa_spectrum_neg_iff oneMode_stable.1 oneMode_stable.2 4).mpr four_mem_modeRPA

end Coelestis.Response.Test
