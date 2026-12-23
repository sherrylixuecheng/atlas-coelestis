import Coelestis.SolidElectronic.EffectiveMassContinuumWindow

/-!
# BS-09 · Tests for the continuum effective-mass window residual

Non-vacuity: on the scalar fibre `H = ℂ` with window `[-1, 1]`, a flat zero band
(smooth, stationary, third derivative bounded by `M = 0`), zero potential, the zero fibre
operator and the constant band state `u = ψ = 1` (Lipschitz with constant `0`) satisfy every
hypothesis of `effective_mass_continuum_window_residual` at `p = 0` and energy `0`.
Known answer: a constant kernel `1` and envelope `1` on a window of length two, plus band
energy `3 · 2`, give the action `7`.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.SolidElectronic

/-- Known answer: `3 · 2 + ∫_{-1}^{1} 1 · 1 = 7`. -/
example :
    continuumEnvelopeAction (-1) 1 (fun _ => 3) (fun _ => 2) (fun _ => 1) 0 = 7 := by
  rw [continuumEnvelopeAction, setIntegral_const,
    Real.volume_real_Icc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  norm_num [Complex.real_smul]

/-- Non-vacuity: every hypothesis holds for the flat band on the scalar fibre. -/
example := effective_mass_continuum_window_residual (H := ℂ) (-1) 1 (fun _ => 0)
  (fun _ => 0) (fun _ => 1) (fun _ => 1) continuous_const continuous_const
  (fun _ => by simp) (LipschitzWith.const (1 : ℂ)) 0 0 0 contDiff_const (by simp)
  (fun _ _ => by simp [iteratedDeriv_const]) 0 (fun _ _ => by simp) (by simp) (by simp)

/-! ### A two-band fibre with a gap and a non-zero potential -/

/-- The two-band fibre `ℂ²`. -/
private abbrev C2 := EuclideanSpace ℂ (Fin 2)

/-- Basis vectors `e₀`, `e₁`. -/
private noncomputable abbrev e (i : Fin 2) : C2 := EuclideanSpace.single i 1

/-- Two flat bands at energies `0` (band `e₀`) and `2` (band `e₁`). -/
private noncomputable def A2 : C2 →ₗ[ℂ] C2 := Matrix.toEuclideanLin (Matrix.diagonal ![0, 2])

private theorem A2_apply (v : C2) (i : Fin 2) : A2 v i = ![(0 : ℂ), 2] i * v i := by
  simp [A2, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

private theorem A2_symm : A2.IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, A2_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, map_ofNat]
  try ring

private theorem A2_e0 : A2 (e 0) = ((0 : ℝ) : ℂ) • e 0 := by
  ext i; fin_cases i <;> simp [A2_apply]

/-- Non-degenerate witness. On `ℂ²` with bands `0` and `2`, band state `u ≡ e₀` (Lipschitz `0`),
window `[-1, 1]`, constant potential `V ≡ 1` and the constant state `ψ ≡ e₁`, the fibre equation
`A e₁ + ∫_{-1}^{1} e₁ = 2 e₁ + 2 e₁ = 4 e₁` holds at energy `4`. The complement `χ = e₁` is non-zero,
so the theorem's off-band term `∫ ‖V‖ ‖χ‖ = 2` is exercised. -/
example := effective_mass_continuum_window_residual (H := C2) (-1) 1 (fun _ => 0)
  (fun _ => 1) (fun _ => e 0) (fun _ => e 1) continuous_const continuous_const
  (fun _ => by simp) (LipschitzWith.const (e 0)) 4 0 0 contDiff_const (by simp)
  (fun _ _ => by simp [iteratedDeriv_const]) A2 A2_symm A2_e0
  (by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    ext i; fin_cases i <;> simp [A2_apply] <;> norm_num)

end Coelestis.SolidElectronic
