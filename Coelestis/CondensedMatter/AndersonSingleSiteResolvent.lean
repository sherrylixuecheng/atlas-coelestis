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
  let E : Matrix ι ι ℂ := Matrix.single k k t
  let G := A⁻¹
  let H := (A + E)⁻¹
  have hGH : G = H + G * (E * H) := by
    calc
      G = G * ((A + E) * H) := by rw [Matrix.mul_nonsing_inv _ hB, mul_one]
      _ = (G * A + G * E) * H := by rw [← Matrix.mul_assoc, mul_add]
      _ = H + G * (E * H) := by rw [Matrix.nonsing_inv_mul _ hA, add_mul,
        one_mul, Matrix.mul_assoc]
  have hRank (i l : ι) : (G * (E * H)) i l = G i k * t * H k l := by
    change (∑ p, G i p * (Matrix.single k k t * H) p l) = _
    rw [Finset.sum_eq_single k]
    · rw [Matrix.single_mul_apply_same]
      ring
    · intro p _ hp
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hp, mul_zero]
    · exact fun h => False.elim (h (Finset.mem_univ _))
  have hRow (l : ι) : (1 + t * G k k) * H k l = G k l := by
    have h := congrArg (fun B : Matrix ι ι ℂ => B k l) hGH
    change G k l = H k l + (G * (E * H)) k l at h
    rw [hRank] at h
    linear_combination -h
  have hDen : 1 + t * G k k ≠ 0 := by
    intro hzero
    have h := hRow k
    rw [hzero, zero_mul] at h
    exact hDiag h.symm
  change H k j = G k j / (1 + t * G k k)
  exact (eq_div_iff hDen).mpr (by rw [mul_comm]; exact hRow j)

theorem anderson_single_site_resolvent_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) (t : ℂ)
    (hA : IsUnit A.det) (hB : IsUnit (A + Matrix.single k k t).det)
    (hDiag : A⁻¹ k k ≠ 0) :
    (A + Matrix.single k k t)⁻¹ k k = ((A⁻¹ k k)⁻¹ + t)⁻¹ := by
  rw [anderson_single_site_resolvent_row A k k t hA hB hDiag]
  have hsplit : (A⁻¹ k k)⁻¹ + t = (1 + t * A⁻¹ k k) / A⁻¹ k k := by
    field_simp [hDiag] <;> ring
  rw [hsplit, inv_div]

theorem anderson_single_site_resolvent_real_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (k : ι) (t : ℝ)
    (hA : IsUnit A.det) (hB : IsUnit (A + Matrix.single k k (t : ℂ)).det)
    (hDiag : A⁻¹ k k ≠ 0)
    (hne : t + ((A⁻¹ k k)⁻¹).re ≠ 0) :
    ‖(A + Matrix.single k k (t : ℂ))⁻¹ k k‖ ≤ |t + ((A⁻¹ k k)⁻¹).re|⁻¹ := by
  rw [anderson_single_site_resolvent_diagonal A k (t : ℂ) hA hB hDiag, norm_inv]
  let z := (A⁻¹ k k)⁻¹ + (t : ℂ)
  have hReal : |t + ((A⁻¹ k k)⁻¹).re| = |z.re| := by
    simp [z, Complex.add_re, add_comm]
  rw [hReal]
  have hp : 0 < |z.re| := by
    rw [← hReal]
    exact abs_pos.mpr hne
  exact (inv_le_inv₀ (hp.trans_le (Complex.abs_re_le_norm z)) hp).mpr
    (Complex.abs_re_le_norm z)

end Coelestis.CondensedMatter
