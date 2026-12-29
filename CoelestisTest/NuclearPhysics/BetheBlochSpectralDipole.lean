import Coelestis.NuclearPhysics.BetheBlochSpectralDipole

/-!
# NP-20 · Spectral dipole stopping tests

Use the phase-rotated three-level harmonic-oscillator matrices from the SP-06 tests.
Their two excited states have positive gaps and the canonical commutator holds on
the ground state and its position image. A cutoff of 2 with `v=1` contains both
kinematic threshold recoils. Separate known values exercise the complex dipole
amplitude and transverse kernel.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics.Test

open Matrix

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

/-- The Born amplitude of a complex transition is squared and divided by the electron count. -/
example : betheDipoleFormSq 1 2 2 (1 + Complex.I) 2 = 1 := by
  have hSqrt : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [betheDipoleFormSq, hSqrt, Complex.normSq_mul, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

open scoped Interval

/-- The transverse integral at `β² = 1/2` from the extended lower endpoint is `log 2 - 1/2`. -/
example : (∫ t in (0 : ℝ)..1, betheTransverseDipoleKernel (1 / 2) t) = Real.log 2 - 1 / 2 := by
  rw [bethe_transverse_dipole_integral_eq (1 / 2) 0 (by norm_num) (by norm_num) le_rfl zero_le_one]
  norm_num <;> ring

/-- The one-electron statewise CCR, both positive gaps and their threshold conditions hold
together, with nonzero projectile velocity, (β=1/2), cutoff 2 and maximum transfer 4. -/
example :
    let D : Matrix (Fin 3) (Fin 3) ℂ := dipole
    let energy := fun n : {n : Fin 3 // n ≠ 0} => spectrum n - spectrum 0
    let weight := fun n : {n : Fin 3 // n ≠ 0} =>
      Coelestis.Spectroscopy.oscillatorStrength 1 2 spectrum D 0 n
    let qMin := fun n => energy n ^ 2 / (2 * 1 * ‖(1 : ℝ)‖ ^ 2)
    let prefactor := betheMassPrefactor 1 1 1 1 (1 / 2)
    (betheBornSoftLoss prefactor 2 energy qMin (fun n => betheDipoleFormSq 1 2 1 (D n 0)) +
        prefactor / 2 * (∫ t in (0 : ℝ)..1, betheTransverseDipoleKernel ((1 / 2) ^ 2) t) +
        ∫ T in (0 : ℝ)..2,
          T * (betheHardTransfer prefactor (1 / 2) 4 T - prefactor / 2 / T ^ 2)) +
      (∫ T in (2 : ℝ)..4, T * betheHardTransfer prefactor (1 / 2) 4 T) =
      prefactor * (Real.log (2 * 1 * ‖(1 : ℝ)‖ ^ 2 * (1 / (1 - (1 / 2) ^ 2)) * 4 /
        betheMeanExcitation weight energy ^ 2) / 2 - (1 / 2) ^ 2) := by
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
  have hSoftRange (n : Fin 3) (_ : n ≠ 0) :
      (spectrum n - spectrum 0) ^ 2 / (2 * 1 * ‖(1 : ℝ)‖ ^ 2) ≤ 2 := by
    fin_cases n <;> norm_num [spectrum]
  have h := bethe_bloch_mass_stopping_of_spectral_dipole spectrum
    (fun _ : Unit => dipole) (fun _ => momentum) potential 0
    (fun _ => dipole_herm) (fun _ => momentum_herm) (fun _ => local_potential)
    (fun _ => by simp) 0 hGround (1 : ℝ) 1 1 1 (1 / 2) 1 2 4 2
    one_ne_zero one_pos (by norm_num) (by norm_num)
    (by simpa using oscillator_hamiltonian) (fun k j i => by cases k; cases j; simpa using hCCR i)
    (fun k j l i => by cases k; cases j; cases l; simpa using hCCRx i)
    (by norm_num) (by norm_num) hSoftRange
  simpa using h

end Coelestis.NuclearPhysics.Test
