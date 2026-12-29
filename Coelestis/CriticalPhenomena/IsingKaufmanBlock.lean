import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Coelestis.CriticalPhenomena.KramersWannier
import Coelestis.CriticalPhenomena.OnsagerIsingLimit

/-!
# CP-05 · Fourier block of the isotropic Kaufman transfer rotation

At positive coupling K and phase 2πt, the two components of a Fourier
mode carry the onsite dual boost and the phased nearest-neighbour boost.
The product combines the two onsite half steps of Kastening's symmetric
form cyclically. Its determinant and trace give the two exponential roots.
The result includes the half-integer momenta of the even spin-flip sector.
It concerns the vector representation, without a spinor lift or a
claim about multiplicities of the spin transfer eigenvalues.

See Kastening, arXiv:cond-mat/0111380v2, p. 3, equations (32)–(37),
and arXiv:cond-mat/0104398v6, p. 6, equations (88)–(93).
-/

set_option autoImplicit false
open Matrix Polynomial
namespace Coelestis.CriticalPhenomena

/-- Onsite rotation in the order of the two components of a cell. -/
noncomputable def isingKaufmanOnsite (K : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cosh (2 * dualCoupling K)), Complex.I * ↑(Real.sinh (2 * dualCoupling K));
    -Complex.I * ↑(Real.sinh (2 * dualCoupling K)), ↑(Real.cosh (2 * dualCoupling K))]

/-- Bond rotation, with forward and backward cyclic shifts in Fourier coordinates. -/
noncomputable def isingKaufmanBond (K t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cosh (2 * K)),
      -Complex.I * ↑(Real.sinh (2 * K)) * Complex.exp (↑(-(2 * Real.pi * t)) * Complex.I);
    Complex.I * ↑(Real.sinh (2 * K)) * Complex.exp (↑(2 * Real.pi * t) * Complex.I),
      ↑(Real.cosh (2 * K))]

noncomputable def isingKaufmanBlock (K t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  isingKaufmanOnsite K * isingKaufmanBond K t

theorem ising_kaufman_block_det (K t : ℝ) :
    (isingKaufmanBlock K t).det = 1 := by
  rw [isingKaufmanBlock, det_mul, isingKaufmanOnsite, isingKaufmanBond,
    det_fin_two_of, det_fin_two_of]
  have hphase : Complex.exp (↑(-(2 * Real.pi * t)) * Complex.I) *
      Complex.exp (↑(2 * Real.pi * t) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hboost (x : ℝ) : (↑(Real.cosh x) : ℂ) ^ 2 - (↑(Real.sinh x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq x
  calc
    _ = ((↑(Real.cosh (2 * dualCoupling K)) : ℂ) ^ 2 -
          (↑(Real.sinh (2 * dualCoupling K)) : ℂ) ^ 2) *
        ((↑(Real.cosh (2 * K)) : ℂ) ^ 2 - (↑(Real.sinh (2 * K)) : ℂ) ^ 2 *
          (Complex.exp (↑(-(2 * Real.pi * t)) * Complex.I) *
            Complex.exp (↑(2 * Real.pi * t) * Complex.I))) := by
      ring_nf
      have hI : Complex.I ^ 4 = 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]
        norm_num
      rw [hI, Complex.I_sq]
      ring
    _ = 1 := by rw [hphase, mul_one, hboost, hboost, one_mul]

theorem ising_kaufman_block_trace (K t : ℝ) (hK : 0 < K) :
    (isingKaufmanBlock K t).trace = 2 * ↑(Real.cosh (onsagerDispersion K t)) := by
  let s := Real.sinh (2 * K)
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have hd : Real.sinh (2 * dualCoupling K) = 1 / s :=
    (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans (sinh_two_mul_dualCoupling hK))
  have hc : Real.cosh (2 * dualCoupling K) * Real.cosh (2 * K) = s + 1 / s := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)
      (add_nonneg hs.le (by positivity))).mp
    rw [mul_pow, Real.cosh_sq, Real.cosh_sq, hd]
    change ((1 / s) ^ 2 + 1) * (s ^ 2 + 1) = _
    field_simp
    <;> ring
  have harg : 1 ≤ s + 1 / s - Real.cos (2 * Real.pi * t) := by
    have h := div_nonneg (sq_nonneg (s - 1)) hs.le
    have he : (s - 1) ^ 2 / s = s + 1 / s - 2 := by field_simp; ring
    rw [he] at h
    linarith [Real.cos_le_one (2 * Real.pi * t)]
  have hdisp : Real.cosh (onsagerDispersion K t) = s + 1 / s - Real.cos (2 * Real.pi * t) :=
    Real.cosh_arcosh harg
  rw [hdisp, isingKaufmanBlock, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, isingKaufmanOnsite, isingKaufmanBond,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  rw [hd, ← hc]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg]
  unfold s
  ring_nf
  simp only [Complex.I_sq]
  field_simp
  <;> ring

theorem ising_kaufman_block_charpoly (K t : ℝ) (hK : 0 < K) :
    (isingKaufmanBlock K t).charpoly =
      (X - C (Real.exp (onsagerDispersion K t) : ℂ)) *
      (X - C (Real.exp (-onsagerDispersion K t) : ℂ)) := by
  rw [charpoly_fin_two, ising_kaufman_block_trace K t hK, ising_kaufman_block_det,
    Real.cosh_eq]
  have hprod : (Real.exp (onsagerDispersion K t) : ℂ) *
      ↑(Real.exp (-onsagerDispersion K t)) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [show 2 * (↑((Real.exp (onsagerDispersion K t) +
      Real.exp (-onsagerDispersion K t)) / 2) : ℂ) =
      ↑(Real.exp (onsagerDispersion K t)) + ↑(Real.exp (-onsagerDispersion K t)) by
    push_cast; ring]
  have h := congrArg (C : ℂ →+* ℂ[X]) hprod
  rw [map_mul, map_one] at h
  rw [map_add, map_one]
  linear_combination -h

theorem ising_kaufman_block_eigenvalue_iff (K t : ℝ) (hK : 0 < K) (z : ℂ) :
    Module.End.HasEigenvalue (isingKaufmanBlock K t).mulVecLin z ↔
      z = ↑(Real.exp (onsagerDispersion K t)) ∨ z = ↑(Real.exp (-onsagerDispersion K t)) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin,
    ising_kaufman_block_charpoly K t hK]
  simp [Polynomial.IsRoot, sub_eq_zero]

end Coelestis.CriticalPhenomena
