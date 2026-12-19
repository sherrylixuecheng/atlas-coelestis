import Coelestis.DFT.MullerFunctional
import Conjectures.MullerQ2Atomic.MullerQ2NeonContinuum

/-!
# Tests for the finite Müller functional

A single occupied orbital is a positive semidefinite idempotent density matrix.
Its Müller energy is the one-body energy when the two-body integrals vanish.
-/

namespace Coelestis.DFT.Test

open Matrix
open scoped ComplexOrder

example : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef ∧
    (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 = 1 :=
  ⟨Matrix.PosSemidef.one, mul_one 1⟩

example : mullerEnergy (3 • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 1 = 3 := by
  rw [mullerEnergy_eq_hfEnergy_of_projection _ _ Matrix.PosSemidef.one (mul_one 1)]
  norm_num [QM.ManyBody.hfEnergy, QM.ManyBody.pairForm, Fin.sum_univ_one, Matrix.one_apply]

end Coelestis.DFT.Test

namespace CoelestisTest.DFT

open MullerQ2NeonContinuum

/-- DF-13.4 supplies one scalar model to all three conditional bounds at the same charge.
The domains are Unit and Bool, so this checks the abstract interface. -/
theorem scalar_muller_bounds {Z : ℝ} (hCut : (Z0 : ℝ) ≤ Z) :
    ∃ M : NeonContinuumModel Z Unit Unit Bool,
      commonBaseline Z + Muller_Z_independent_offset_lower - cMuller / Z ≤ M.E_M ∧
      M.E_0 ≤ commonBaseline Z + exact_Z_independent_offset_upper + cExact / Z ∧
      gap_cert ≤ M.E_M - M.E_0 ∧ (6484 / 1000000 : ℝ) < M.E_M - M.E_0 ∧ M.E_0 < M.E_M := by
  have hMin : (Z_min : ℝ) ≤ Z :=
    (by norm_num [Z_min, Z0] : (Z_min : ℝ) ≤ (Z0 : ℝ)).trans hCut
  obtain ⟨M⟩ := neon_continuum_model_nonvacuous Z hMin
  exact ⟨M, M.muller_lower hMin, M.exact_upper hMin, muller_q2_neon_continuum_disproof M hCut⟩

example : ∃ M : NeonContinuumModel (Z0 : ℝ) Unit Unit Bool, M.E_0 < M.E_M := by
  obtain ⟨M, _, _, _, _, hGap⟩ := scalar_muller_bounds (Z := (Z0 : ℝ)) le_rfl
  exact ⟨M, hGap⟩

end CoelestisTest.DFT
