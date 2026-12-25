import Coelestis.CriticalPhenomena.IsingOrderedSymbolRoot

/-!
# CP-06 · Injectivity of the finite ordered-phase Ising compression

For any finite Fourier window S, multiply a polynomial supported in S
by the actual square-root symbol and retain its S coefficients. This
has zero kernel: the symbol has strictly positive real part, so a zero
output forces the polynomial to vanish. Consecutive windows give the
finite Toeplitz sections. This does not evaluate their determinants or
identify a spin correlation with such a determinant.
-/

set_option autoImplicit false
open AddCircle MeasureTheory
open scoped ComplexConjugate
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOneOrderedCompression : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Positive real part for the physical branch, not its square. -/
theorem ising_symbol_accretive {k : ℝ} (hk : |k| < 1) :
    Continuous (fun x => Complex.exp (isingDiagonalLogSymbol k x)) ∧
    ∀ x, 0 < (Complex.exp (isingDiagonalLogSymbol k x)).re := by
  let a := fun x : AddCircle (1 : ℝ) => 1 - (k : ℂ) * AddCircle.fourier 1 x
  have hp (x) : 0 < (a x).re := by
    have hn : ‖(k : ℂ) * AddCircle.fourier 1 x‖ < 1 := by
      simpa [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, Complex.norm_real] using hk
    simp only [a, Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr (((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans_lt hn)
  have hne (x) : a x ≠ 0 := fun h => by simpa [h] using hp x
  have he : (fun x => Complex.exp (isingDiagonalLogSymbol k x)) =
      fun x => (‖a x‖ : ℂ) / a x := funext fun x => (ising_ordered_symbol_root hk x).1
  constructor
  · rw [he]
    have ha : Continuous a := by unfold a; fun_prop
    exact (Complex.continuous_ofReal.comp ha.norm).div ha hne
  · intro x
    rw [show Complex.exp (isingDiagonalLogSymbol k x) = (‖a x‖ : ℂ) / a x from congrFun he x]
    simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos (norm_pos_iff.mpr (hne x)) (hp x))
      (Complex.normSq_pos.mpr (hne x))

/-- No nonzero finite trigonometric polynomial is killed by compression
of multiplication by the ordered-phase symbol to its own frequencies. -/
theorem ising_ordered_section_injective {k : ℝ} (hk : |k| < 1)
    (S : Finset ℤ) (c : ℤ → ℂ)
    (P : AddCircle (1 : ℝ) → ℂ)
    (hP : P = ∑ j ∈ S, c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ))
    (hzero : ∀ j ∈ S, AddCircle.fourierCoeff
      (fun x => Complex.exp (isingDiagonalLogSymbol k x) * P x) j = 0) :
    ∀ j ∈ S, c j = 0 := by
  let f := fun x => Complex.exp (isingDiagonalLogSymbol k x) * P x
  have hc : Continuous P := by
    rw [hP]
    have hSum : (∑ j ∈ S, c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ)) =
        fun x => ∑ j ∈ S, (c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ)) x := by
      funext x
      rw [Finset.sum_apply]
    rw [hSum]
    exact continuous_finsetSum S fun j _ => (AddCircle.fourier j).continuous.const_smul (c j)
  have hf : Continuous f := (ising_symbol_accretive hk).1.mul hc
  let g := fun x => conj (P x) * f x
  have hg : Continuous g := by unfold g; fun_prop
  have hz : (∫ x, g x ∂haarAddCircle) = 0 := by
    have he (x) : g x = ∑ j ∈ S, conj (c j) * (AddCircle.fourier (-j) x • f x) := by
      change conj (P x) * f x = _
      rw [hP]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
        Finset.sum_mul, AddCircle.fourier_neg, mul_assoc]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ =>
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_const_mul]
    change conj (c j) * AddCircle.fourierCoeff f j = 0
    rw [show AddCircle.fourierCoeff f j = 0 from hzero j hj, mul_zero]
  have hr (x) : (g x).re = Complex.normSq (P x) *
      (Complex.exp (isingDiagonalLogSymbol k x)).re := by
    unfold g f
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.mul_re]
    simp [mul_comm]
  have hvanish : P = 0 := by
    funext x
    change P x = 0
    by_contra hx
    have hpos : 0 < ∫ y, (g y).re ∂haarAddCircle := by
      apply integral_pos_of_integrable_nonneg_ne_zero (x := x) hg.re
        (hg.re.integrable_of_hasCompactSupport (.of_compactSpace _))
      · intro y
        change 0 ≤ (g y).re
        rw [hr]
        exact mul_nonneg (Complex.normSq_nonneg _) ((ising_symbol_accretive hk).2 y).le
      · change (g x).re ≠ 0
        rw [hr]
        exact (mul_pos (Complex.normSq_pos.mpr hx) ((ising_symbol_accretive hk).2 x)).ne'
    have hi : Integrable g haarAddCircle := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi' : (∫ y, (g y).re ∂haarAddCircle) = 0 := by
      simpa only [RCLike.re_to_complex, hz, Complex.zero_re] using integral_re hi
    exact hpos.ne' hi'
  intro j hj
  have h := congrArg (fun u : AddCircle (1 : ℝ) → ℂ => AddCircle.fourierCoeff u j) hP
  have hsum := fourierCoeff_sum S
    (fun j => c j • (AddCircle.fourier j : AddCircle (1 : ℝ) → ℂ))
    (fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
  rw [hvanish, hsum] at h
  simp only [Finset.sum_apply, fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier] at h
  simpa [Pi.single_apply, hj, AddCircle.fourierCoeff] using h.symm

end Coelestis.CriticalPhenomena
