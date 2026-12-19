import Coelestis.MeanField.McWeenyPurification
import Mathlib.Data.Fin.VecNotation

/-! # MF-18 · Fractional diagonal occupations and a fixed half mode. -/

set_option autoImplicit false

namespace CoelestisTest.MeanField

open Coelestis.MeanField Matrix
open Filter
open scoped Topology

private noncomputable def occupations : Fin 2 → ℂ := ![1 / 4, 3 / 4]

private noncomputable def fractional : Matrix (Fin 2) (Fin 2) ℂ := diagonal occupations

private theorem fractional_herm : fractional.IsHermitian := by
  change fractionalᴴ = fractional
  rw [fractional, diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  fin_cases i <;> simp [occupations, Pi.star_apply]

private theorem fractional_spectrum (i : Fin 2) :
    fractional_herm.eigenvalues i = 1 / 4 ∨ fractional_herm.eigenvalues i = 3 / 4 := by
  have h := fractional_herm.eigenvalues_mem_spectrum_real i
  rw [← spectrum.algebraMap_mem_iff ℂ] at h
  change _ ∈ spectrum ℂ (diagonal occupations) at h
  rw [spectrum_diagonal] at h
  obtain ⟨j, hj⟩ := h
  have hre := congrArg Complex.re hj
  change (occupations j).re = (↑(fractional_herm.eigenvalues i) : ℂ).re at hre
  rw [Complex.ofReal_re] at hre
  fin_cases j
  · left
    rw [← hre]
    norm_num [occupations, Complex.div_re]
  · right
    rw [← hre]
    norm_num [occupations, Complex.div_re]

example : Tendsto (fun n => mcweenyIter n fractional) atTop
    (𝓝 (mcweenyProjector fractional_herm)) := by
  apply (mcweeny_tendsto_projector fractional_herm ?_ ?_).1
  · intro i
    rcases fractional_spectrum i with h | h <;> rw [h] <;> norm_num
  · intro i
    rcases fractional_spectrum i with h | h <;> rw [h] <;> norm_num

example : mcweenyIter 1 fractional = diagonal (![5 / 32, 27 / 32] : Fin 2 → ℂ) := by
  simp only [mcweenyIter, mcweenyStep, fractional]
  rw [diagonal_pow, diagonal_pow, ← diagonal_ofNat' 3, ← diagonal_ofNat' 2,
    diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_sub]
  apply congrArg diagonal
  funext i
  fin_cases i <;> norm_num [occupations, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]

example (n : ℕ) :
    mcweenyIter n (diagonal (![1 / 2] : Fin 1 → ℂ)) *ᵥ (![1] : Fin 1 → ℂ) =
      (1 / 2 : ℂ) • (![1] : Fin 1 → ℂ) := by
  apply mcweeny_half_mode
  funext i
  fin_cases i
  rw [mulVec_diagonal]
  simp

end CoelestisTest.MeanField
