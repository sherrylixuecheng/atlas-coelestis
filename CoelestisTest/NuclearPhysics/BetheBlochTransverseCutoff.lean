import Coelestis.NuclearPhysics.BetheBlochTransverseCutoff

/-! NP-20: a finite transverse tail and the two-cutoff oscillator witness. -/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.Test

open Matrix Coelestis.Spectroscopy
open scoped Interval BigOperators

/-- The nonzero endpoint has an analytically known tail at `b = s = 1/2`. -/
example : (∫ t in (0 : ℝ)..(1 / 2), betheTransverseDipoleKernel (1 / 2) t) =
    -Real.log (3 / 4) - 1 / 6 := by
  have hAll := bethe_transverse_dipole_integral_eq (1 / 2) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hFinite := bethe_transverse_dipole_integral_eq (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSplit := (bethe_transverse_dipole_tail (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).1
  norm_num at hAll hFinite
  linarith only [hAll, hFinite, hSplit]

-- The SP-06 three-state oscillator, in the same phase convention as the spectral dipole test.
private def dipole : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1 - Complex.I; 0, 1 + Complex.I, 0]

private def momentum : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -Complex.I, 0; Complex.I, 0, -1 - Complex.I; 0, -1 + Complex.I, 0]

private def spectrum : Fin 3 → ℝ := ![1, 3, 2]

private noncomputable def potential : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (dipole * dipole)

private theorem dipole_herm : dipole.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dipole, conjTranspose_apply, Complex.ext_iff]

private theorem momentum_herm : momentum.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [momentum, conjTranspose_apply, Complex.ext_iff]

private theorem local_potential : potential * dipole = dipole * potential := by
  simp only [potential, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]

private theorem oscillator_hamiltonian : diagonal (fun n => (spectrum n : ℂ)) =
    ((1 / (2 * 1) : ℝ) : ℂ) • (momentum * momentum) + potential := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [potential, momentum, dipole, spectrum, diagonal, Complex.ext_iff] <;>
    norm_num

private theorem oscillator_commutator :
    ⁅dipole, momentum⁆ = diagonal ![2 * Complex.I, 2 * Complex.I, -4 * Complex.I] := by
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [momentum, dipole, diagonal, Complex.ext_iff] <;> norm_num

/-- Both channel thresholds fit inside the transverse cutoff of 2, strictly below the
longitudinal matching cutoff of 4. The finite-endpoint weighted stopping correction is bounded. -/
example :
    let excited := {n : Fin 3 // n ≠ 0}
    let endpoint := fun n : excited => (spectrum n - spectrum 0) ^ 2 / 4
    let weight := fun n : excited => oscillatorStrength 1 2 spectrum dipole 0 n
    let error := 2 * ∑ n, weight n *
      (∫ t in (0 : ℝ)..endpoint n, betheTransverseDipoleKernel (1 / 4) t)
    0 ≤ error ∧ error ≤ 1 / 6 := by
  dsimp only
  have hCCR (i : Fin 3) : ⁅dipole, momentum⁆ i 0 =
      (Complex.I * ((2 : ℝ) : ℂ)) * (1 : Matrix (Fin 3) (Fin 3) ℂ) i 0 := by
    rw [oscillator_commutator, Matrix.one_apply]
    fin_cases i <;> simp [diagonal, mul_comm]
  have hCCRx (i : Fin 3) : (⁅dipole, momentum⁆ * dipole) i 0 =
      (Complex.I * ((2 : ℝ) : ℂ)) * dipole i 0 := by
    rw [oscillator_commutator]
    fin_cases i <;> simp [dipole, diagonal, Matrix.mul_apply, mul_comm]
  have hGround (n : Fin 3) (hn : n ≠ 0) : spectrum 0 < spectrum n := by
    fin_cases n <;> first | exact (hn rfl).elim | norm_num [spectrum]
  have hEndpoint (n : Fin 3) (_ : n ≠ 0) :
      (spectrum n - spectrum 0) ^ 2 / (2 * 1 * ‖(1 : ℝ)‖ ^ 2) / 2 ≤ 1 := by
    fin_cases n <;> norm_num [spectrum]
  have h := bethe_bloch_mass_stopping_of_finite_transverse_dipole spectrum
    (fun _ : Unit => dipole) (fun _ => momentum) potential 0
    (fun _ => dipole_herm) (fun _ => momentum_herm) (fun _ => local_potential)
    (fun _ => by simp) 0 hGround (1 : ℝ) 1 1 1 (1 / 2) 1 2 8 4 2 1
    one_ne_zero one_pos (by norm_num) (by norm_num) zero_le_one one_pos
    (by simpa using oscillator_hamiltonian) (fun k j i => by cases k; cases j; simpa using hCCR i)
    (fun k j l i => by cases k; cases j; cases l; simpa using hCCRx i)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hEndpoint
  have hTail := h.2
  have hCard : Fintype.card Unit = 1 := by simp
  norm_num [betheMassPrefactor, hCard, div_div] at hTail ⊢ <;> exact hTail

end Coelestis.NuclearPhysics.Test
