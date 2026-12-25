import Coelestis.ParticlePhysics.YangMillsCutoffComparison

/-!
# Tests for PP-13: eigenvalue versus proper-time cut-off, Nielsen–Olesen modes

Witnesses: the sector `b = 1, e = 0, L = 1` with `μ = 1 ≤ Λ = 2` satisfies the hypotheses of the
finite-cut-off comparison; `b = 1, e = 0` has no Nielsen–Olesen mode. Known answers: the
per-mode error vanishes at the reference eigenvalue `λ = 1`; the lowest mode `(0, 0, 0)` lies
below the cut-off `Λ = 1` of the sector `b = 1, e = 0, L = 1` and `(1, 0, 0)` (eigenvalue `3`) does
not; the gluon sector `b = 1, e = 2` has lowest eigenvalue `-1`; a zero mode has no Gaussian
integral; the complex Gaussian at `z = 1` is `√(2π)`; one mode at `λ = -1` gives the imaginary
part `π/2`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics.YangMillsCutoffComparison

open Matrix Filter Topology MeasureTheory Coelestis.ParticlePhysics

/-- Known answer: no error at the reference eigenvalue. -/
example (ε T : ℝ) : modeCutoffError 1 ε T = 0 := by simp [modeCutoffError]

/-- Known answer: the lowest mode is below the cut-off `Λ = 1`, the first excited Landau level
  (eigenvalue `3`) is not. -/
example : ((0, 0, 0) : ℕ × ℤ × ℤ) ∈ cutoffModes 1 0 1 1 ∧
    ((1, 0, 0) : ℕ × ℤ × ℤ) ∉ cutoffModes 1 0 1 1 := by
  rw [mem_cutoffModes one_pos one_pos, mem_cutoffModes one_pos one_pos]
  constructor <;> norm_num [torusEigenvalue]

/-- The comparison applies to `b = 1, e = 0, L = 1, μ = 1, Λ = 2`. -/
example : |sectorModeAction 1 0 1 2 1 - 1 / (2 * Real.pi * 1 ^ 2) *
        (-Real.log ((∫ y : cutoffModes 1 0 1 2 → ℝ, Real.exp (-(y ⬝ᵥ
            (diagonal (fun x : cutoffModes 1 0 1 2 => torusEigenvalue 1 0 1 x) *ᵥ y)) /
              (2 * 1))) /
          Real.sqrt ((2 * Real.pi) ^ Fintype.card (cutoffModes 1 0 1 2))) +
        (cutoffModes 1 0 1 2).card * modeWeight 1 (1 / 2 ^ 2) (1 / 1 ^ 2))| ≤
      1 / (2 * Real.pi * 1 ^ 2) *
        (∑ x ∈ cutoffModes 1 0 1 2, modeCutoffError (torusEigenvalue 1 0 1 x) (1 / 2 ^ 2)
            (1 / 1 ^ 2) +
          1 / 2 * Real.log ((1 / 1 ^ 2) / (1 / 2 ^ 2)) * sectorHeatSum 1 0 1 (1 / 2 ^ 2)) :=
  sector_eigenvalueCutoff_comparison one_pos (by norm_num) one_pos one_pos (by norm_num)

/-- No Nielsen–Olesen mode for `b = 1, e = 0`. -/
example (L : ℝ) : ∀ x, 0 < torusEigenvalue 1 0 L x :=
  (allModes_pos_iff zero_le_one).mpr one_pos

/-- Known answer: the gluon sector `b = 1, e = 2` has lowest eigenvalue `-1`. -/
example (L : ℝ) : torusEigenvalue 1 (2 * 1) L (0, 0, 0) = -1 :=
  (gluon_nielsenOlesen_mode one_pos).1

/-- Known answer: a zero mode has no Gaussian integral. -/
example : ¬ Integrable (fun y : ℝ => Real.exp (-(0 * y ^ 2) / 2)) :=
  gaussian_not_integrable_of_nonpos le_rfl

/-- Known answer: at `z = 1` the complex Gaussian is `√(2π)`. -/
example : ∫ y : ℝ, Complex.exp (-(1 / 2) * (y : ℂ) ^ 2) = (Real.sqrt (2 * Real.pi) : ℂ) := by
  have h := complex_gaussian_mode (z := 1) (by norm_num)
  simpa using h

/-- Known answer: one mode at `λ = -1` gives the boundary value `0 + (π/2)·1·i`. -/
example : Tendsto (fun η : ℝ => ∑ x ∈ ({()} : Finset Unit),
      1 / 2 * Complex.log (((fun _ : Unit => (-1 : ℝ)) x : ℂ) + η * Complex.I)) (𝓝[>] 0)
    (𝓝 (Real.pi / 2 * Complex.I)) := by
  have h := truncated_imaginary_part ({()} : Finset Unit) (fun _ => (-1 : ℝ)) (by simp)
  have hval : ((∑ x ∈ ({()} : Finset Unit), 1 / 2 * Real.log |(fun _ : Unit => (-1 : ℝ)) x| : ℝ) : ℂ) +
      Real.pi / 2 * (((({()} : Finset Unit).filter fun x => (fun _ : Unit => (-1 : ℝ)) x < 0).card :
        ℕ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I := by
    simp
  rw [hval] at h
  exact h

end CoelestisTest.ParticlePhysics.YangMillsCutoffComparison
