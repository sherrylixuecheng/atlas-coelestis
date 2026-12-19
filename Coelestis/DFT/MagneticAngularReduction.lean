import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# DF-33 · Angular sector factor of the planar magnetic operator

At fixed nonzero radius, the covariant angular derivative is
−i ∂θ/r + a. Applying it to the integer angular character exp(i m θ)
gives the spectral factor m/r+a; applying it twice yields the
angular potential term used in the imported radial ordering theorem.
The entire complex angular profile includes the real circle.
The radial form domains and spectral assembly are outside scope.
-/
namespace Coelestis.DFT

open Complex

/-- Entire extension of an angular Fourier character. -/
noncomputable def magneticAngularWave (m : ℤ) (θ : ℂ) : ℂ := exp (I * m * θ)

/-- The fixed-radius covariant angular derivative. -/
noncomputable def magneticAngular (a r : ℂ) (u : ℂ → ℂ) (θ : ℂ) : ℂ :=
  -I / r * deriv u θ + a * u θ

/-- The first and squared covariant angular derivatives have the expected
Fourier character eigenvalues. -/
theorem magnetic_angular_sector (m : ℤ) (a r : ℂ) (hr : r ≠ 0) :
    magneticAngular a r (magneticAngularWave m) =
      fun θ ↦ ((m : ℂ) / r + a) * magneticAngularWave m θ := by
  funext θ
  have hDer : HasDerivAt (magneticAngularWave m)
      (magneticAngularWave m θ * (I * m)) θ := by
    unfold magneticAngularWave
    simpa using ((hasDerivAt_id θ).const_mul (I * (m : ℂ))).cexp
  unfold magneticAngular
  rw [hDer.deriv]
  have hI := Complex.I_sq
  field_simp
  linear_combination -(m : ℂ) * magneticAngularWave m θ * hI

theorem magnetic_angular_sector_sq (m : ℤ) (a r : ℂ) (hr : r ≠ 0) :
    magneticAngular a r (magneticAngular a r (magneticAngularWave m)) =
      fun θ ↦ ((m : ℂ) / r + a) ^ 2 * magneticAngularWave m θ := by
  rw [magnetic_angular_sector m a r hr]
  funext θ
  have hDer : HasDerivAt (magneticAngularWave m)
      (magneticAngularWave m θ * (I * m)) θ := by
    unfold magneticAngularWave
    simpa using ((hasDerivAt_id θ).const_mul (I * (m : ℂ))).cexp
  have hDer2 := hDer.const_mul ((m : ℂ) / r + a)
  have hLin := congrFun (magnetic_angular_sector m a r hr) θ
  unfold magneticAngular at hLin ⊢
  rw [hDer2.deriv, hDer.deriv] at *
  linear_combination (((m : ℂ) / r + a)) * hLin

end Coelestis.DFT
