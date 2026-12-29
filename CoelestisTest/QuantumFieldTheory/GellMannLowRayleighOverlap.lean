import Coelestis.QuantumFieldTheory.GellMannLowRayleighOverlap

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

private noncomputable def scalarShift : ℂ →L[ℂ] ℂ :=
  ((1 / 4 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

private theorem scalarShift_norm : ‖scalarShift‖ = 1 / 4 := by
  rw [scalarShift, norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real]
  norm_num

/-- A nonzero perturbation preserves overlap in the scalar model. The
interacting state carries a different phase from the free reference. -/
example : ⟪(1 : ℂ), Complex.I⟫_ℂ ≠ 0 := by
  refine gellMannLow_rayleigh_overlap_ne_zero 0 scalarShift (by simp) (1 : ℂ) Complex.I
    0 1 zero_lt_one (by simp) Complex.norm_I ?_ ?_ ?_ ?_
  · simp
  · intro x hx
    have hx0 : x = 0 := by simpa [RCLike.inner_apply] using hx
    simp [hx0]
  · intro x hx
    have expectation (u : ℂ) (hu : ‖u‖ = 1) : (⟪u, scalarShift u⟫_ℂ).re = 1 / 4 := by
      change (⟪u, ((1 / 4 : ℝ) : ℂ) • u⟫_ℂ).re = _
      have hNorm : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
        (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
      rw [inner_smul_right, Complex.re_ofReal_mul, hNorm, hu, one_pow, mul_one]
    rw [zero_add, expectation Complex.I Complex.norm_I, expectation x hx]
  · rw [scalarShift_norm]
    norm_num

private abbrev TwoMode := EuclideanSpace ℂ (Fin 2)

private noncomputable def mode (i : Fin 2) : TwoMode := EuclideanSpace.single i 1

private noncomputable def freeTwoMode : TwoMode →L[ℂ] TwoMode :=
  InnerProductSpace.rankOne ℂ (mode 1) (mode 1)

private noncomputable def perturbTwoMode : TwoMode →L[ℂ] TwoMode :=
  ((1 / 4 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ TwoMode

/-- The two-mode gap is attained on the second basis vector. The scalar
perturbation shifts both energies and leaves the first basis vector minimizing. -/
example :
    (‖mode 1‖ = 1 ∧ ⟪mode 0, mode 1⟫_ℂ = 0 ∧ freeTwoMode (mode 1) = mode 1) ∧
      (1 / 2 ≤ ‖⟪mode 0, mode 0⟫_ℂ‖ ^ 2 ∧ ‖⟪mode 0, mode 0⟫_ℂ‖ ^ 2 = 1) := by
  have hNorm (i : Fin 2) : ‖mode i‖ = 1 := by simp [mode]
  have hInner (i : Fin 2) (u : TwoMode) : ⟪mode i, u⟫_ℂ = u i := by
    simp [mode, EuclideanSpace.inner_single_left]
  have hOrth : ⟪mode 0, mode 1⟫_ℂ = 0 := by
    rw [hInner]
    simp [mode]
  have hGround : freeTwoMode (mode 0) = 0 := by
    rw [freeTwoMode, InnerProductSpace.rankOne_apply, hInner]
    simp [mode]
  have hFreeOrthogonal (u : TwoMode) (hu : ⟪mode 0, u⟫_ℂ = 0) : freeTwoMode u = u := by
    rw [hInner] at hu
    rw [freeTwoMode, InnerProductSpace.rankOne_apply, hInner]
    ext i
    fin_cases i <;> simp [mode, PiLp.smul_apply, hu, smul_eq_mul]
  have hPositive : freeTwoMode.IsPositive :=
    InnerProductSpace.isPositive_rankOne_self (mode 1)
  have hPerturbNorm : ‖perturbTwoMode‖ = 1 / 4 := by
    rw [perturbTwoMode, norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real]
    norm_num
  have hRealNorm (u : TwoMode) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  have hGap (u : TwoMode) (hu : ⟪mode 0, u⟫_ℂ = 0) :
      (0 + 1 : ℝ) * ‖u‖ ^ 2 ≤ (⟪u, freeTwoMode u⟫_ℂ).re := by
    rw [hFreeOrthogonal u hu, hRealNorm]
    simp
  have hShiftRayleigh (u : TwoMode) (hu : ‖u‖ = 1) :
      (⟪u, perturbTwoMode u⟫_ℂ).re = 1 / 4 := by
    change (⟪u, ((1 / 4 : ℝ) : ℂ) • u⟫_ℂ).re = _
    rw [inner_smul_right, Complex.re_ofReal_mul, hRealNorm, hu, one_pow, mul_one]
  have hMin (u : TwoMode) (hu : ‖u‖ = 1) :
      (⟪mode 0, (freeTwoMode + perturbTwoMode) (mode 0)⟫_ℂ).re ≤
        (⟪u, (freeTwoMode + perturbTwoMode) u⟫_ℂ).re := by
    simp only [add_apply, inner_add_right, Complex.add_re, hGround, zero_add,
      hShiftRayleigh (mode 0) (hNorm 0), hShiftRayleigh u hu]
    have hNonnegative : 0 ≤ (⟪u, freeTwoMode u⟫_ℂ).re := hPositive.re_inner_nonneg_right u
    linarith
  have hBound := gellMannLow_rayleigh_overlap_bound freeTwoMode perturbTwoMode
    hPositive.isSelfAdjoint (mode 0) (mode 0) 0 1 zero_lt_one (hNorm 0) (hNorm 0)
    (by simpa using hGround) hGap hMin
  refine ⟨⟨hNorm 1, hOrth, hFreeOrthogonal (mode 1) hOrth⟩, ?_, ?_⟩
  · rw [hPerturbNorm] at hBound
    norm_num at hBound ⊢
    exact hBound
  · rw [hInner]
    simp [mode]

end Coelestis.QuantumFieldTheory
