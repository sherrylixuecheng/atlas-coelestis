import Mathlib

/-!
# CD-07 · Single-site resolvent denominator in finite volume

Hold the other site energies fixed and add t at one diagonal site of
the invertible shifted finite-volume Hamiltonian. The resolvent identity
gives an exact scalar denominator for that site's row and diagonal
entry. For real t, away from the real part of the pole, the diagonal
Green function is bounded by the reciprocal of the real distance.
This is a finite-volume input to conditional fractional-moment estimates.
Disorder averaging and almost-sure localization are separate.
-/

set_option autoImplicit false
open Complex Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

theorem anderson_single_site_resolvent_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k j : ι) (t : ℂ)
    (hA : IsUnit A.det) (hB : IsUnit (A + Matrix.single k k t).det)
    (hDiag : A⁻¹ k k ≠ 0) :
    (A + Matrix.single k k t)⁻¹ k j = A⁻¹ k j / (1 + t * A⁻¹ k k) := by
  sorry

theorem anderson_single_site_resolvent_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) (t : ℂ)
    (hA : IsUnit A.det) (hB : IsUnit (A + Matrix.single k k t).det)
    (hDiag : A⁻¹ k k ≠ 0) :
    (A + Matrix.single k k t)⁻¹ k k = ((A⁻¹ k k)⁻¹ + t)⁻¹ := by
  sorry

theorem anderson_single_site_resolvent_real_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) (t : ℝ)
    (hA : IsUnit A.det) (hB : IsUnit (A + Matrix.single k k (t : ℂ)).det)
    (hDiag : A⁻¹ k k ≠ 0)
    (hne : t + ((A⁻¹ k k)⁻¹).re ≠ 0) :
    ‖(A + Matrix.single k k (t : ℂ))⁻¹ k k‖ ≤ |t + ((A⁻¹ k k)⁻¹).re|⁻¹ := by
  sorry

end Coelestis.CondensedMatter
