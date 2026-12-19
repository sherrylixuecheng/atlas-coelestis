import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# AM-22 · Steady state and decay modes of the resonantly driven optical Bloch system

A two-level atom in a resonant rotating frame is modeled by the affine optical Bloch
equations with Rabi frequency `Ω`, spontaneous emission rate `Γ > 0`, and no pure
dephasing. The transverse decay rate is `Γ/2`. We use inversion `z = ρee - ρgg`
and the quadrature convention `y' = -Γ y/2 - Ω z`. The stationary equations are
solved by elimination. Expanding the determinant of the homogeneous part gives one
real root and an underdamped conjugate pair. Rationalizing the square root bounds the
difference between the sideband mode frequency and the Rabi frequency.

These are results about Bloch modes. Connecting them to fluorescence requires the
dipole correlation and its Fourier transform. Intensities, line shapes, and maxima
of the combined spectrum are outside this module.
-/

namespace Coelestis.AMOPhysics

open Matrix

/-- Resonant Bloch equations on the Cartesian vector `(x, y, z)`. -/
def IsResonantBlochSteady (Γ Ω x y z : ℝ) : Prop :=
  -Γ / 2 * x = 0 ∧ -Γ / 2 * y - Ω * z = 0 ∧ Ω * y - Γ * (z + 1) = 0

/-- The radiatively damped resonant Bloch system has one stationary vector. -/
theorem resonant_bloch_steady_iff (Γ Ω x y z : ℝ) (hΓ : 0 < Γ) :
    IsResonantBlochSteady Γ Ω x y z ↔
      x = 0 ∧ y = 2 * Ω * Γ / (Γ ^ 2 + 2 * Ω ^ 2) ∧
        z = -Γ ^ 2 / (Γ ^ 2 + 2 * Ω ^ 2) := by
  have hden : 0 < Γ ^ 2 + 2 * Ω ^ 2 := by positivity
  constructor
  · rintro ⟨hx, hy, hz⟩
    refine ⟨(mul_eq_zero.mp hx).resolve_left (by linarith), ?_, ?_⟩
    · apply (eq_div_iff hden.ne').2
      linear_combination -2 * Γ * hy + 2 * Ω * hz
    · apply (eq_div_iff hden.ne').2
      linear_combination -2 * Ω * hy - Γ * hz
  · rintro ⟨rfl, rfl, rfl⟩
    unfold IsResonantBlochSteady
    refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- The homogeneous Bloch generator, acting on complexified deviations from steady state. -/
noncomputable def resonantBlochGenerator (Γ Ω : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-(Γ : ℂ) / 2, 0, 0;
    0, -(Γ : ℂ) / 2, -(Ω : ℂ);
    0, (Ω : ℂ), -(Γ : ℂ)]

/-- In the underdamped regime the characteristic roots are the central decay mode and
a conjugate pair with decay rate `3Γ/4` and angular frequency `√(Ω² − Γ²/16)`. -/
theorem resonant_bloch_modes (Γ Ω : ℝ) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) (s : ℂ) :
    (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - resonantBlochGenerator Γ Ω).det = 0 ↔
      s = -(Γ : ℂ) / 2 ∨
      s = -(3 * (Γ : ℂ) / 4) + (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ) * Complex.I ∨
      s = -(3 * (Γ : ℂ) / 4) - (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ) * Complex.I := by
  let μ := (Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) : ℂ)
  have hμ : μ ^ 2 = (Ω : ℂ) ^ 2 - ((Γ : ℂ) / 4) ^ 2 := by
    dsimp [μ]
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hUnder.le)
  change _ ↔ s = _ ∨ s = _ + μ * Complex.I ∨ s = _ - μ * Complex.I
  have hdet :
      (s • (1 : Matrix (Fin 3) (Fin 3) ℂ) - resonantBlochGenerator Γ Ω).det =
        (s - (-(Γ : ℂ) / 2)) *
          ((s - (-(3 * (Γ : ℂ) / 4) + μ * Complex.I)) *
           (s - (-(3 * (Γ : ℂ) / 4) - μ * Complex.I))) := by
    rw [Matrix.det_fin_three]
    simp [resonantBlochGenerator]
    ring_nf
    simp [Complex.I_sq, hμ]
    ring
  rw [hdet, mul_eq_zero, mul_eq_zero]
  simp only [sub_eq_zero]

/-- For positive Rabi frequency in the underdamped regime, the Rabi frequency
overestimates the sideband mode frequency by at most `Γ²/(16 Ω)`. -/
theorem resonant_bloch_sideband_shift (Γ Ω : ℝ) (hΩ : 0 < Ω) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) :
    0 ≤ Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ∧
    Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ≤ Γ ^ 2 / (16 * Ω) := by
  let μ := Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2)
  have hμ : μ ^ 2 = Ω ^ 2 - (Γ / 4) ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hUnder.le)
  have hμnonneg : 0 ≤ μ := Real.sqrt_nonneg _
  have hμle : μ ≤ Ω := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < μ + Ω by positivity), sq_nonneg (Γ / 4)]
  change 0 ≤ Ω - μ ∧ Ω - μ ≤ _
  refine ⟨sub_nonneg.mpr hμle, (le_div_iff₀ (by positivity)).2 ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hμle) hμnonneg]

end Coelestis.AMOPhysics
