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
  sorry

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
  sorry

/-- For positive Rabi frequency in the underdamped regime, the Rabi frequency
overestimates the sideband mode frequency by at most `Γ²/(16 Ω)`. -/
theorem resonant_bloch_sideband_shift (Γ Ω : ℝ) (hΩ : 0 < Ω) (hUnder : (Γ / 4) ^ 2 < Ω ^ 2) :
    0 ≤ Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ∧
    Ω - Real.sqrt (Ω ^ 2 - (Γ / 4) ^ 2) ≤ Γ ^ 2 / (16 * Ω) := by
  sorry

end Coelestis.AMOPhysics
