import Coelestis.CriticalPhenomena.IsingSquaredSymbolSzego

/-!
# CP-06 · Ordered-phase square root of the diagonal Toeplitz symbol

On the unit momentum circle and for |k|<1, the denominator
a = 1 − k z has positive real part. The continuous branch
obtained from the existing logarithmic symbol is |a|/a,
of modulus one. Its square is the rational symbol used in
the preceding determinant calculation. A correlation
determinant representation and its Szegő limit remain separate.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneOrderedSymbolRoot : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem ising_ordered_symbol_root {k : ℝ} (hk : |k| < 1) (x : AddCircle (1 : ℝ)) :
    let a : ℂ := 1 - (k : ℂ) * AddCircle.fourier 1 x
    Complex.exp (isingDiagonalLogSymbol k x) = (‖a‖ : ℂ) / a ∧
      ‖Complex.exp (isingDiagonalLogSymbol k x)‖ = 1 ∧
      Complex.exp (isingDiagonalLogSymbol k x) ^ 2 = isingSquaredSymbol k x := by
  let z := (k : ℂ) * AddCircle.fourier 1 x
  let a := 1 - z
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, Complex.norm_real] using hk
  have ha : 0 < a.re := by
    have h := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    simp only [a, Complex.sub_re, Complex.one_re]
    linarith
  have hane : a ≠ 0 := by
    intro he
    simp [he] at ha
  have harg : a.arg ≠ Real.pi := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
    intro he
    rw [he, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_pos]
  have hlog : isingDiagonalLogSymbol k x = (conj (Complex.log a) - Complex.log a) / 2 := by
    rw [isingDiagonalLogSymbol, AddCircle.fourier_neg]
    have hc : 1 - (k : ℂ) * conj (AddCircle.fourier 1 x) = conj a := by simp [a, z]
    rw [hc, Complex.log_conj a harg]
  have hsum : isingDiagonalLogSymbol k x + Complex.log a =
      ((Complex.log a).re : ℂ) := by
    rw [hlog]
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring
  have hexp : Complex.exp (isingDiagonalLogSymbol k x) = (‖a‖ : ℂ) / a := by
    apply (eq_div_iff hane).mpr
    calc
      _ = Complex.exp (isingDiagonalLogSymbol k x + Complex.log a) := by
        rw [Complex.exp_add, Complex.exp_log hane]
      _ = _ := by
        rw [hsum, ← Complex.ofReal_exp, Complex.log_re, Real.exp_log (norm_pos_iff.mpr hane)]
  refine ⟨hexp, ?_, ?_⟩
  · rw [hexp, norm_div, Complex.norm_of_nonneg (norm_nonneg a),
      div_self (norm_ne_zero_iff.mpr hane)]
  · rw [ising_squared_symbol_eq_exp hk, pow_two, ← Complex.exp_add, two_mul]

end Coelestis.CriticalPhenomena