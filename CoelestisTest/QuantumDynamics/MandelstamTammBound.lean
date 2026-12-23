import Coelestis.QuantumDynamics.MandelstamTammBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

open Coelestis.QuantumDynamics

open scoped InnerProductSpace

/-- Non-vacuity: the stationary state `ψ ≡ 1` of the zero Hamiltonian on `ℂ`, with `ℏ = 1`
and the identity observable, satisfies every hypothesis of the speed bound, and the bound applies. -/
example := mandelstam_tamm_speed_bound (V := ℂ) 0 (ContinuousLinearMap.id ℂ ℂ)
  (by intro x y; simp) (by intro x y; simp) (ℏ := 1) one_pos
  (ψ := fun _ => (1 : ℂ)) (t := 0) (by simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ))

/-- Known answer: an eigenvector has zero spread; for the identity on `ℂ` and `ψ = 1`,
`ΔA = 0`. -/
example : quantumStdDev (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) = 0 := by
  simp [quantumStdDev, RCLike.inner_apply]

namespace CoelestisTest.QuantumDynamics.MandelstamTammBound

/-! A qubit with `H = σₓ`, `A = σ_y`, `ℏ = 1` on `ψ(t) = exp(−iσₓt)|0⟩`. At `t = 0` both spreads
are `ΔH = ΔA = 1 > 0`, so the speed bound reads `|d⟨σ_y⟩/dt| ≤ 2`; the actual rate is `−2`
(see the QD-28 test), so the bound is attained. -/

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

/-- The Pauli operator `σ_y = −i|0⟩⟨1| + i|1⟩⟨0|`. -/
private noncomputable def sigmaY : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (innerSL ℂ e1).smulRight (-Complex.I • e0) + (innerSL ℂ e0).smulRight (Complex.I • e1)

private lemma sigmaY_apply (x : EuclideanSpace ℂ (Fin 2)) :
    sigmaY x = ⟪e1, x⟫_ℂ • (-Complex.I • e0) + ⟪e0, x⟫_ℂ • (Complex.I • e1) := rfl

private lemma sigmaY_symm : sigmaY.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪sigmaY x, y⟫_ℂ = ⟪x, sigmaY y⟫_ℂ
  rw [sigmaY_apply, sigmaY_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_conj_symm, inner_neg_left, inner_neg_right, map_neg, Complex.conj_I]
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

/-- Known answer: `ΔH = 1` in `|0⟩`. -/
example : quantumStdDev sigmaX (traj 0) = 1 := by
  simp [traj, quantumStdDev, sigmaX_apply, EuclideanSpace.inner_single_left]

/-- Known answer: `ΔA = ‖σ_y|0⟩ − ⟨σ_y⟩|0⟩‖ = ‖i|1⟩‖ = 1` in `|0⟩`. -/
private lemma sigmaY_spread : quantumStdDev sigmaY (traj 0) = 1 := by
  simp [traj, quantumStdDev, sigmaY_apply, EuclideanSpace.inner_single_left, norm_smul,
    PiLp.norm_single]

/-- The speed bound with both spreads positive. -/
example : ‖deriv (fun s => ⟪traj s, sigmaY (traj s)⟫_ℂ) 0‖ ≤ 2 := by
  have h := (mandelstam_tamm_speed_bound sigmaX sigmaY sigmaX_symm sigmaY_symm one_pos
    (traj_hasDerivAt 0)).2
  have hX : quantumStdDev sigmaX (traj 0) = 1 := by
    simp [traj, quantumStdDev, sigmaX_apply, EuclideanSpace.inner_single_left]
  rw [hX, sigmaY_spread] at h
  simpa using h

end CoelestisTest.QuantumDynamics.MandelstamTammBound
