import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Exponentially localized coefficients give a regular Bloch synthesis (BS-15)

In any finite lattice dimension, exponentially decaying scalar Fourier
coefficients yield a convergent Fourier synthesis on the complex tube, holomorphic
on complex affine lines in the tube. A uniform exponential majorant proves
differentiability by Weierstrass' theorem. The result can be applied to each
coordinate of a finite-dimensional frame. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex
namespace Coelestis.SolidElectronic

def latticeFreqSize {d : ℕ} (n : Fin d → ℤ) : ℕ := ∑ j, (n j).natAbs

noncomputable def wannierFourierTerm {d : ℕ}
    (c : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) (z : Fin d → ℂ) : ℂ :=
  c n * Complex.exp (Complex.I * ∑ j, (n j : ℂ) * z j)

private theorem latticeFreqMajorant_summable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Summable (fun n : Fin d → ℤ => Real.exp (-b * (latticeFreqSize n : ℝ))) := by
  have hg : Summable (fun n : ℤ => Real.exp (-b * (n.natAbs : ℝ))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hb)
  induction d using Nat.rec with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)
    apply e.summable_iff.mp
    have h := summable_mul_of_summable_norm hg.norm ih.norm
    convert h using 1
    funext n
    change Real.exp (-b * (latticeFreqSize (Fin.cons n.1 n.2) : ℝ)) = _
    simp only [latticeFreqSize, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Nat.cast_add, mul_add, Real.exp_add]

/-- The lattice Fourier synthesis with exponentially localized coefficients is
holomorphic along complex affine lines wherever their image lies inside the tube. -/
theorem wannier_exponential_fourier_holomorphic_line {d : ℕ}
    (c : (Fin d → ℤ) → ℂ) {a b M : ℝ} (hb : b < a)
    (hc : ∀ n, ‖c n‖ ≤ M * Real.exp (-a * (latticeFreqSize n : ℝ)))
    (p q : Fin d → ℂ) :
    DifferentiableOn ℂ
      (fun w => ∑' n, wannierFourierTerm c n (fun j => p j + w * q j))
      {w | ∀ j, |(p j + w * q j).im| < b} := by
  let U : Set ℂ := {w | ∀ j, |(p j + w * q j).im| < b}
  have hU : IsOpen U := by
    convert isOpen_iInter_of_finite (fun j : Fin d =>
      isOpen_lt (show Continuous (fun w : ℂ => |(p j + w * q j).im|) by fun_prop)
        (continuous_const (y := b))) using 1
    ext w
    simp [U]
  refine differentiableOn_tsum_of_summable_norm
    ((latticeFreqMajorant_summable (d := d) (sub_pos.mpr hb)).mul_left M) ?_ hU ?_
  · intro n
    unfold wannierFourierTerm
    fun_prop
  · intro n w hw
    change ∀ j, |(p j + w * q j).im| < b at hw
    rw [wannierFourierTerm, norm_mul, Complex.norm_exp]
    have hphase : (Complex.I * ∑ j, (n j : ℂ) * (p j + w * q j)).re ≤
        b * (latticeFreqSize n : ℝ) := by
      rw [Complex.I_mul_re, Complex.im_sum, ← Finset.sum_neg_distrib]
      simp only [latticeFreqSize, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
      calc
        -((n j : ℝ) * (p j + w * q j).im) ≤ |(n j : ℝ) * (p j + w * q j).im| :=
          neg_le_abs _
        _ = |(n j : ℝ)| * |(p j + w * q j).im| := abs_mul _ _
        _ ≤ b * |(n j : ℝ)| := by
          rw [mul_comm b]
          exact mul_le_mul_of_nonneg_left (hw j).le (abs_nonneg _)
        _ = _ := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc
      _ ≤ (M * Real.exp (-a * (latticeFreqSize n : ℝ))) *
          Real.exp (b * (latticeFreqSize n : ℝ)) :=
        mul_le_mul (hc n) (Real.exp_le_exp.mpr hphase) (by positivity)
          (le_trans (norm_nonneg _) (hc n))
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

end Coelestis.SolidElectronic
