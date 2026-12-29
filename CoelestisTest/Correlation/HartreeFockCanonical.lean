import Coelestis.Correlation.HartreeFockCanonical

/-! The one-electron two-orbital model has a canonical minimum. Its diagonal one-body example
gives energies `-1, 1`, while zero integrals make both levels degenerate. -/

set_option autoImplicit false

namespace CoelestisTest.Correlation

open Matrix QM.ManyBody Coelestis.Correlation Coelestis.ManyBody Coelestis.QuantumFoundations
open scoped Kronecker

private def groundOcc : Finset (Fin 2) := {0}

private def levels (i : Fin 2) : ℝ := if i = 0 then -1 else 1

private noncomputable def oneElectronH : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun i => (levels i : ℂ))

example :
    ∃ w ∈ unitaryGroup (Fin 2) ℂ, ∃ ε : Fin 2 → ℝ,
      (∀ u ∈ unitaryGroup (Fin 2) ℂ,
        hfEnergy oneElectronH 0 (rdm1 (slaterState w groundOcc)) ≤
          hfEnergy oneElectronH 0 (rdm1 (slaterState u groundOcc))) ∧
      fockMatrix (wᴴ * oneElectronH * w) ((w ⊗ₖ w)ᴴ * 0 * (w ⊗ₖ w)) groundOcc =
        diagonal (fun i => (ε i : ℂ)) := by
  refine exists_canonical_hartreeFock_minimum oneElectronH 0 ?_ isHermitian_zero groundOcc
  rw [IsHermitian, oneElectronH, diagonal_conjTranspose]
  simp

private theorem gapped_diagonal_reference : fockMatrix oneElectronH 0 groundOcc = diagonal (fun i => (levels i : ℂ)) ∧
    ∀ i ∈ groundOcc, ∀ a ∉ groundOcc, levels i < levels a := by
  constructor
  · ext i j
    simp [fockMatrix, oneElectronH]
  · intro i hi a ha
    fin_cases i <;> fin_cases a <;> norm_num [groundOcc, levels] at *

example :
    let g : Determinant (Fin 2) 1 := ⟨groundOcc, by simp [groundOcc]⟩
    rsEnergy (detEnergy levels) (mpFluctuation oneElectronH 0 levels) g 2 = 0 := by
  dsimp only
  let g : Determinant (Fin 2) 1 := ⟨groundOcc, by simp [groundOcc]⟩
  have hh : oneElectronH.IsHermitian := by
    rw [IsHermitian, oneElectronH, diagonal_conjTranspose]
    simp
  have mp := moller_plesset_of_canonical_hartreeFock oneElectronH 0 hh isHermitian_zero g levels
    gapped_diagonal_reference.1 gapped_diagonal_reference.2
  simpa [antisymmetrizedIntegral] using mp.2.2.1

example (ε : Fin 2 → ℝ)
    (hcanon : fockMatrix 0 0 groundOcc = diagonal (fun i => (ε i : ℂ))) :
    ¬ (∀ i ∈ groundOcc, ∀ a ∉ groundOcc, ε i < ε a) :=
  zero_integrals_no_canonical_gap groundOcc 0 1 (by simp [groundOcc])
    (by simp [groundOcc]) ε hcanon

end CoelestisTest.Correlation
