import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# VR-09 · Dunham term differences through quadratic order

Dunham (1932), p. 725, expands the term value of a diatomic rotating vibrator in
powers of `v + 1/2` and `J (J + 1)`. Here the real coefficients through total
degree two are given. Subtracting adjacent rotational terms factors the spacing,
and taking its difference between adjacent vibrational levels isolates the
mixed coefficient. All term values use a common energy unit.

The truncation is a model hypothesis. The WKB derivation of the coefficients,
higher-order terms, and spectral error bounds are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

/-- Six Dunham coefficients through total degree two. -/
structure DunhamQuadratic where
  Y00 : ℝ
  Y10 : ℝ
  Y01 : ℝ
  Y20 : ℝ
  Y11 : ℝ
  Y02 : ℝ

/-- The quadratic Dunham term value at vibrational index `v` and rotational index `J`. -/
noncomputable def dunhamTerm (Y : DunhamQuadratic) (v J : ℕ) : ℝ :=
  let x : ℝ := (v : ℝ) + 1 / 2
  let z : ℝ := (J : ℝ) * ((J : ℝ) + 1)
  Y.Y00 + Y.Y10 * x + Y.Y01 * z + Y.Y20 * x ^ 2 + Y.Y11 * x * z + Y.Y02 * z ^ 2

/-- Rotational spacing within a fixed vibrational level. -/
theorem dunham_rotational_spacing (Y : DunhamQuadratic) (v J : ℕ) :
    dunhamTerm Y v (J + 1) - dunhamTerm Y v J =
      2 * ((J : ℝ) + 1) *
        (Y.Y01 + Y.Y11 * ((v : ℝ) + 1 / 2) + 2 * Y.Y02 * ((J : ℝ) + 1) ^ 2) := by
  unfold dunhamTerm
  push_cast
  ring

/-- A mixed term difference isolates the vibration–rotation coefficient. -/
theorem dunham_mixed_spacing (Y : DunhamQuadratic) (v J : ℕ) :
    (dunhamTerm Y (v + 1) (J + 1) - dunhamTerm Y (v + 1) J) -
      (dunhamTerm Y v (J + 1) - dunhamTerm Y v J) =
      2 * ((J : ℝ) + 1) * Y.Y11 := by
  rw [dunham_rotational_spacing, dunham_rotational_spacing]
  push_cast
  ring

end Coelestis.VibrationRotation
