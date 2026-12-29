import Coelestis.CondensedMatter.TKNNFermiSmooth

/-!
# CD-12 · Constant gapped Bloch Hamiltonian

With the cutoff above a constant zero Hamiltonian, the smooth Fermi
projector is the identity, including in the degenerate two-band case.
-/

set_option autoImplicit false
open Coelestis.SolidElectronic
open scoped Matrix

namespace Coelestis.CondensedMatter

private theorem zero_bloch_gap : (1 : ℝ) ∉ spectrum ℝ (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  exact (spectrum.mem_iff.mp h) (by simp)

private theorem zero_bloch_fermiProjector :
    tknnFermiProjector 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  unfold tknnFermiProjector
  rw [show (0 : Matrix (Fin 2) (Fin 2) ℂ) = algebraMap ℝ _ 0 from (map_zero _).symm,
    cfc_algebraMap]
  norm_num

example :
    ∃ U : ℝ × ℝ → Matrix (Fin 2)
        (tknnFermiOccupation 1 (Matrix.isHermitian_zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian)) ℂ,
      (∀ i j, ContDiff ℝ 2 (fun k => U k i j)) ∧
      (∀ k, (U k)ᴴ * U k = 1) ∧
      U 0 * (U 0)ᴴ = 1 := by
  obtain ⟨U, hSmooth, hIso, hFrame⟩ := tknn_exists_fermiFrame_on_brillouinSquare
    (n := 2) 1 (fun _ : ℝ × ℝ => (0 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ => Matrix.isHermitian_zero) (fun _ => zero_bloch_gap) (fun _ _ => contDiff_const)
  have hZero : (0 : ℝ) ∈ Set.Icc (-1) (2 * Real.pi + 1) := ⟨by norm_num, by positivity⟩
  exact ⟨U, hSmooth, hIso, (hFrame 0 ⟨hZero, hZero⟩).trans zero_bloch_fermiProjector⟩

example (e hbar : ℝ) :
    tknnFermiHallConductance e hbar 1 (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (fun _ => Matrix.isHermitian_zero) = 0 := by
  obtain ⟨C, hC, hHall⟩ := tknn_fermiHallConductance_integer_of_gapped_hamiltonian
    e hbar 1 (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ => Matrix.isHermitian_zero) (fun _ => zero_bloch_gap)
    (fun _ _ => contDiff_const) (fun _ => rfl) (fun _ => rfl)
  have hChern :
      tknnProjectorChernIntegral (fun _ : ℝ × ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    have hDeriv (k v : ℝ × ℝ) :
        wannierProjectorDerivative (fun _ : ℝ × ℝ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) k v = 0 := by
      ext i j
      simp [wannierProjectorDerivative]
    simp [tknnProjectorChernIntegral, wannierProjectorTraceCurvature, hDeriv]
  simp only [zero_bloch_fermiProjector, hChern] at hC
  rw [hHall, ← hC, mul_zero]

end Coelestis.CondensedMatter
