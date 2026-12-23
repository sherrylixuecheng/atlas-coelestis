import Coelestis.QuantumDynamics.MandelstamTammOrthogonalization

/-!
Tests for QD-03 (orthogonalization time): a qubit with `H = σₓ` and `ℏ = 1` started in `|0⟩`
evolves into the orthogonal state `-i|1⟩` at `t = π/2`. All hypotheses of
`mandelstam_tamm_orthogonalization_time` hold together, `ΔE = 1`, and the bound `π/2 ≤ |t|` is
attained.
-/

open Coelestis.QuantumDynamics

open scoped InnerProductSpace

namespace CoelestisTest.QuantumDynamics.MandelstamTammOrthogonalization

/-- Basis state `|0⟩`. -/
private noncomputable abbrev e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- Basis state `|1⟩`. -/
private noncomputable abbrev e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- The Pauli operator `σₓ = |0⟩⟨1| + |1⟩⟨0|`. -/
private noncomputable def sigmaX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ e1).smulRight e0 + (innerSL ℂ e0).smulRight e1

private lemma sigmaX_apply (x : EuclideanSpace ℂ (Fin 2)) :
    sigmaX x = ⟪e1, x⟫_ℂ • e0 + ⟪e0, x⟫_ℂ • e1 := rfl

private lemma sigmaX_symm : sigmaX.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪sigmaX x, y⟫_ℂ = ⟪x, sigmaX y⟫_ℂ
  rw [sigmaX_apply, sigmaX_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

/-- The trajectory `ψ(t) = cos t |0⟩ - i sin t |1⟩ = exp(-iσₓt)|0⟩`. -/
private noncomputable def traj (t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  (Real.cos t : ℂ) • e0 + (-(Complex.I * (Real.sin t : ℂ))) • e1

private lemma traj_hasDerivAt (s : ℝ) :
    HasDerivAt traj (-((Complex.I / ((1 : ℝ) : ℂ)) • sigmaX (traj s))) s := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (((-Real.sin s : ℝ)) : ℂ) s :=
    (Real.hasDerivAt_cos s).ofReal_comp
  have hs : HasDerivAt (fun t : ℝ => -(Complex.I * (Real.sin t : ℂ)))
      (-(Complex.I * ((Real.cos s : ℝ) : ℂ))) s :=
    ((Real.hasDerivAt_sin s).ofReal_comp.const_mul Complex.I).neg
  have h := (hc.smul_const e0).add (hs.smul_const e1)
  convert h using 1
  · rfl
  rw [sigmaX_apply, traj]
  simp only [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
  ext i
  fin_cases i
  · simp; rw [← mul_assoc, Complex.I_mul_I]; ring
  · simp

/-- Non-vacuity: every hypothesis of the orthogonalization-time bound holds for the qubit,
orthogonality being reached at `t = π/2`. -/
example : 0 < quantumStdDev sigmaX (traj 0) ∧
    Real.pi * 1 / (2 * quantumStdDev sigmaX (traj 0)) ≤ |Real.pi / 2| :=
  mandelstam_tamm_orthogonalization_time sigmaX sigmaX_symm one_pos traj_hasDerivAt
    (by simp [traj]) (by simp [traj, EuclideanSpace.inner_single_left])

/-- Known answer: the energy spread of `|0⟩` under `σₓ` is `ΔE = 1`. -/
example : quantumStdDev sigmaX e0 = 1 := by
  simp [quantumStdDev, sigmaX_apply, EuclideanSpace.inner_single_left]

/-- Known answer: the bound is attained, `πℏ/(2ΔE) = π/2` for this qubit. -/
example : Real.pi * 1 / (2 * quantumStdDev sigmaX (traj 0)) = Real.pi / 2 := by
  simp [traj, quantumStdDev, sigmaX_apply, EuclideanSpace.inner_single_left]

end CoelestisTest.QuantumDynamics.MandelstamTammOrthogonalization
