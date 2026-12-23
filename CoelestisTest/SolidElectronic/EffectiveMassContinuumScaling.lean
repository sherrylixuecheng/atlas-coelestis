import Coelestis.SolidElectronic.EffectiveMassContinuumScaling

open Coelestis.SolidElectronic
open Set MeasureTheory
open scoped InnerProductSpace

-- An explicit weak kernel and constant envelope have convolution energy 2δ².
example (δ : ℝ) (hδ : 0 < δ) :
    continuumEnvelopeAction (-δ) δ (fun _ => 0) (fun _ => (δ : ℂ)) (fun _ => 1) 0 =
      (2 * δ ^ 2 : ℝ) := by
  have hwin : -δ ≤ δ := by linarith
  rw [continuumEnvelopeAction, setIntegral_const, Real.volume_real_Icc_of_le hwin]
  push_cast
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_neg, zero_add, mul_one]
  ring

-- A constant unit fibre state solves the nonzero convolution equation on [-1,1].
example : ‖effectiveMassLeakage (1 : ℂ) 1‖ ≤
    (∫ q in Icc (-1 : ℝ) 1, ‖(2 : ℂ)‖ * ‖(1 : ℂ)‖) / 1 := by
  refine effective_mass_continuum_gap_leakage (-1) 1 (1 : ℂ) (by simp)
    (fun _ => 1) (fun _ => 2) (0 : ℂ →ₗ[ℂ] ℂ) ?_ 0 4 1 0 (by norm_num) ?_ ?_ ?_
  · intro x y
    simp
  · simp
  · intro v hv
    have hv' : v = 0 := by simpa [RCLike.inner_apply] using hv
    simp [hv']
  · have hwin : (-1 : ℝ) ≤ 1 := by norm_num
    rw [setIntegral_const, Real.volume_real_Icc_of_le hwin]
    norm_num [Complex.real_smul, smul_eq_mul]

/-! ### BS-41.2 on a two-band fibre -/

/-- The two-band fibre `ℂ²` with basis vectors `e₀`, `e₁`. -/
private abbrev C2s := EuclideanSpace ℂ (Fin 2)

private noncomputable abbrev es (i : Fin 2) : C2s := EuclideanSpace.single i 1

/-- Flat bands at `0` (band `e₀`) and `4` (band `e₁`). -/
private noncomputable def A4 : C2s →ₗ[ℂ] C2s := Matrix.toEuclideanLin (Matrix.diagonal ![0, 4])

private theorem A4_apply (v : C2s) (i : Fin 2) : A4 v i = ![(0 : ℂ), 4] i * v i := by
  simp [A4, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

private theorem A4_symm : A4.IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, A4_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, map_ofNat]
  try ring

/-- BS-41.2 instantiated. Bands `0` and `4` on `ℂ²`, band state `u ≡ e₀`, weak kernel
`V_δ ≡ δ` (so `K = 1`), envelope state `ψ_δ ≡ e₀` and energy `E(δ) = ∫_{-δ}^{δ} δ = 2δ²`. The
fibre equation holds for every `δ ∈ (0, 1]`, and the gap on the complement `ℂ e₁` is
`|4 − 2δ²| ≥ 2 = g`, so every hypothesis of the scaled-residual theorem holds with a non-zero
kernel and a non-trivial band complement. -/
example := effective_mass_continuum_scaled_residual (H := C2s) (fun _ => 0)
  (fun δ _ => (δ : ℂ)) (fun _ => es 0) (fun _ _ => es 0) (fun δ => 2 * δ ^ 2) (fun _ => A4)
  2 0 1 1 (by norm_num) le_rfl zero_le_one zero_le_one
  (fun _ => continuous_const) (fun _ => continuous_const) (fun _ => by simp)
  (LipschitzWith.const (es 0)) contDiff_const (by simp)
  (fun _ _ => by simp [iteratedDeriv_const]) (fun _ => A4_symm)
  (fun _ => by ext i; fin_cases i <;> simp [A4_apply])
  (fun δ hδ _ _ v hv => by
    have hv0 : v 0 = 0 := by simpa [EuclideanSpace.inner_single_left] using hv
    have hres : A4 v - ((2 * δ ^ 2 : ℝ) : ℂ) • v = ((4 - 2 * δ ^ 2 : ℝ) : ℂ) • v := by
      ext i; fin_cases i
      · simp [A4_apply, hv0]
      · simp [A4_apply]; ring
    have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.1.le hδ.2
    rw [hres, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  (fun δ hδ _ _ => by simp [abs_of_pos hδ.1])
  (fun _ _ _ _ => by simp)
  (fun δ hδ _ _ => by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [hδ.1])]
    ext i; fin_cases i <;> simp [A4_apply]; ring)
