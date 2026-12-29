import Coelestis.DFT.GorlingLevyBranchExistence

/-! # Existence of the Görling–Levy branch: witnesses and known answers (DF-19.9, DF-19.10)

Two levels `e = (0, 1)`, reference `g = 0` (simple and strictly lowest).

* DF-19.9, known answer: with diagonal `W = diag(2, 3)`, `U = diag(1, 0)`, `C = diag(5, 7)` the
  reference row of the eigen equation decouples, and intermediate normalization forces the
  energy branch to be exactly `E(λ) = λ (W − U)_00 − λ² C_00 = λ − 5λ²` near `0`.
* DF-19.10, witness: `W = U = 0` (so `W − U` is Hermitian) and the same `C`; all hypotheses
  hold together and the theorem applies.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.DFT.GorlingLevyBranchExistence

open Coelestis.DFT

/-- Two Kohn–Sham levels. -/
def eT : Fin 2 → ℝ := ![0, 1]

/-- Diagonal interaction. -/
noncomputable def WT : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]

/-- Diagonal Hartree–exchange potential. -/
noncomputable def UT : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]

/-- Diagonal second-order potential. -/
noncomputable def CT : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![5, 7]

theorem eT_simple : ∀ i : Fin 2, i ≠ 0 → eT i ≠ eT 0 := by
  intro i hi
  fin_cases i <;> simp_all [eT]

theorem eT_ground : ∀ i : Fin 2, i ≠ 0 → eT 0 < eT i := by
  intro i hi
  fin_cases i <;> simp_all [eT]

/-- Known answer: the reference energy branch is `λ − 5λ²` near `0`. -/
example : ∃ Eb : ℝ → ℂ, Eb 0 = 0 ∧ ∀ᶠ μ in 𝓝 (0 : ℝ), Eb μ = μ - 5 * μ ^ 2 := by
  obtain ⟨ψ, -, -, Eb, hb, hn, -, hE0, -⟩ :=
    gorlingLevy_branch_exists_of_simple eT WT UT CT 0 eT_simple
  refine ⟨Eb, by simpa [eT] using hE0, ?_⟩
  have hW00 : (WT - UT) 0 0 = 1 := by norm_num [WT, UT]
  have hW01 : (WT - UT) 0 1 = 0 := by norm_num [WT, UT, Matrix.diagonal_apply]
  have hC00 : CT 0 0 = 5 := by norm_num [CT]
  have hC01 : CT 0 1 = 0 := by norm_num [CT, Matrix.diagonal_apply]
  have he0 : ((eT 0 : ℝ) : ℂ) = 0 := by simp [eT]
  filter_upwards [hb, hn] with μ hbμ hnμ
  have h := hbμ 0
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hnμ, hW00, hW01, hC00, hC01, he0] at h
  linear_combination -h

/-- Witness for DF-19.10: every hypothesis holds for the two-level system with `W = U = 0`. -/
example : ∃ (ψ : ℝ → Fin 2 → ℂ) (Eb : ℝ → ℂ),
    (∀ᶠ μ in 𝓝 (0 : ℝ), ψ μ 0 = 1) ∧ Eb 0 = eT 0 ∧
    (deriv (deriv Eb) 0 / 2).re + (CT 0 0).re =
      FQChem.StatePrep.PerturbationTheory.quadraticShift eT (0 - 0) 0 := by
  obtain ⟨ψ, Eb, -, hn, -, hE0, -, -, hGL2⟩ :=
    gorlingLevy_gl2_of_simple_level eT 0 0 CT 0 eT_ground
      (by rw [sub_self]; exact Matrix.isHermitian_zero)
  exact ⟨ψ, Eb, hn, hE0, hGL2⟩

end CoelestisTest.DFT.GorlingLevyBranchExistence
