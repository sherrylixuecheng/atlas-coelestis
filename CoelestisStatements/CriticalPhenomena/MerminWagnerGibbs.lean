import Mathlib
import CoelestisStatements.Nonequilibrium.ParallelWalkUncertainty

/-!
# CP-11 · Finite Gibbs Bogoliubov inequality

Work in an energy eigenbasis, with arbitrary degeneracies. Positive weights
obey Gibbs detailed balance; no normalization is needed by homogeneity.
The one-channel entropy estimate from NE-41 bounds each transition, then
Cauchy–Schwarz controls the commutator. No spin dispersion estimate is assumed.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix
namespace Coelestis.CriticalPhenomena

variable {ι : Type*} [Fintype ι]

noncomputable def mwAverage (p : ι → ℝ) (A : Matrix ι ι ℂ) : ℂ :=
  ∑ i, (p i : ℂ) * A i i

theorem mw_bracket (p : ι → ℝ) (A B : Matrix ι ι ℂ) :
    mwAverage p ⁅A,B⁆ =
      ∑ i, ∑ j, ((p i - p j : ℝ) : ℂ) * A i j * B j i := by
  have ordered (X Y : Matrix ι ι ℂ) :
      mwAverage p (X * Y) = ∑ i, ∑ j, (p i : ℂ) * X i j * Y j i := by
    simp only [mwAverage, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  have reversed :
      mwAverage p (B * A) = ∑ i, ∑ j, (p j : ℂ) * A i j * B j i := by
    rw [ordered, Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => by ring))
  have linear : mwAverage p (A * B - B * A) =
      mwAverage p (A * B) - mwAverage p (B * A) := by
    simp only [mwAverage, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [Ring.lie_def, linear, ordered, reversed]
  simp_rw [Complex.ofReal_sub, sub_mul, ← Finset.sum_sub_distrib]

theorem mw_anticommutator (p : ι → ℝ) (A : Matrix ι ι ℂ) :
    (mwAverage p (Aᴴ * A + A * Aᴴ)).re =
      ∑ i, ∑ j, (p i + p j) * ‖A j i‖ ^ 2 := by
  have norm_entry (a : ℂ) : star a * a = (‖a‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have left : (mwAverage p (Aᴴ * A)).re = ∑ i, ∑ j, p i * ‖A j i‖ ^ 2 := by
    simp only [mwAverage, Matrix.mul_apply, Finset.mul_sum, Complex.re_sum,
      Matrix.conjTranspose_apply, norm_entry, ← Complex.ofReal_mul, Complex.ofReal_re]
  have right : (mwAverage p (A * Aᴴ)).re = ∑ i, ∑ j, p j * ‖A j i‖ ^ 2 := by
    unfold mwAverage
    simp only [Matrix.mul_apply, Finset.mul_sum, Complex.re_sum, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (A j i), norm_entry, ← Complex.ofReal_mul, Complex.ofReal_re]
  have linear : mwAverage p (Aᴴ * A + A * Aᴴ) =
      mwAverage p (Aᴴ * A) + mwAverage p (A * Aᴴ) := by
    simp only [mwAverage, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [linear, Complex.add_re, left, right]
  simp_rw [add_mul, Finset.sum_add_distrib]

theorem mw_double_bracket [DecidableEq ι] (p E : ι → ℝ) (C : Matrix ι ι ℂ) :
    (mwAverage p ⁅C, ⁅diagonal (fun i => (E i : ℂ)), Cᴴ⁆⁆).re =
      ∑ i, ∑ j, (p i - p j) * (E j - E i) * ‖C i j‖ ^ 2 := by
  have entry (i j : ι) :
      (⁅diagonal (fun k => (E k : ℂ)), Cᴴ⁆ : Matrix ι ι ℂ) j i =
        ((E j - E i : ℝ) : ℂ) * star (C i j) := by
    simp only [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.conjTranspose_apply, Complex.ofReal_sub]
    ring
  rw [mw_bracket]
  simp only [Complex.re_sum, entry]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have factor :
      ((p i - p j : ℝ) : ℂ) * C i j * (((E j - E i : ℝ) : ℂ) * star (C i j)) =
        ((p i - p j : ℝ) : ℂ) * ((E j - E i : ℝ) : ℂ) *
          (star (C i j) * C i j) := by ring
  rw [factor, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Detailed balance includes equal eigenvalues without dividing by a gap. -/
theorem mw_transition {a b β d : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (h : Real.log (a / b) = β * d) :
    0 ≤ (a-b)*d ∧ (a-b)^2 ≤ (a+b) * (β/2 * ((a-b)*d)) := by
  have hs := Coelestis.Nonequilibrium.parallelWalkUncertainty
    (fun _ : Unit => a) (fun _ : Unit => b) (fun _ : Unit => 1)
    (fun _ => ha) (fun _ => hb) (T := 1) one_pos
  have bound : (a-b)^2 ≤ (a+b) * (β/2 * ((a-b)*d)) := by
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, h] at hs
    linarith
  have nonneg : 0 ≤ (a + b) * (β / 2 * ((a - b) * d)) :=
    (sq_nonneg _).trans bound
  exact ⟨nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right nonneg (add_pos ha hb)) (half_pos hβ), bound⟩

theorem mw_finite_bogoliubov [DecidableEq ι] (p E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < p i) (hβ : 0 < β)
    (h : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (A C : Matrix ι ι ℂ) :
    ‖mwAverage p ⁅C,A⁆‖ ^ 2 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re *
      (β/2 * (mwAverage p ⁅C, ⁅diagonal (fun i => (E i : ℂ)), Cᴴ⁆⁆).re) := by
  classical
  let w (ij : ι × ι) : ℝ := p ij.1 + p ij.2
  let d (ij : ι × ι) : ℝ := p ij.1 - p ij.2
  let t (ij : ι × ι) : ℝ := d ij * (E ij.2 - E ij.1)
  let C₀ (ij : ι × ι) := C ij.1 ij.2
  let A₀ (ij : ι × ι) := A ij.2 ij.1
  let x (ij : ι × ι) := Real.sqrt (w ij) * ‖A₀ ij‖
  let y (ij : ι × ι) := Real.sqrt (β / 2 * t ij) * ‖C₀ ij‖
  have hw (ij : ι × ι) : 0 ≤ w ij := (add_pos (hp _) (hp _)).le
  have ht (ij : ι × ι) : 0 ≤ β / 2 * t ij :=
    mul_nonneg (half_pos hβ).le (mw_transition (hp _) (hp _) hβ (h ij.1 ij.2)).1
  have hx (ij : ι × ι) : x ij ^ 2 = w ij * ‖A₀ ij‖ ^ 2 := by
    simp only [x, mul_pow, Real.sq_sqrt (hw ij)]
  have hy (ij : ι × ι) : y ij ^ 2 = β / 2 * (t ij * ‖C₀ ij‖ ^ 2) := by
    rw [show y ij = Real.sqrt (β / 2 * t ij) * ‖C₀ ij‖ from rfl,
      mul_pow, Real.sq_sqrt (ht ij), mul_assoc]
  let term (ij : ι × ι) : ℂ := (d ij : ℂ) * C₀ ij * A₀ ij
  have pointwise (ij : ι × ι) : ‖term ij‖ ≤ x ij * y ij := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by dsimp [x, y]; positivity)
    rw [mul_pow, hx, hy]
    simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have estimate := (mw_transition (hp _) (hp _) hβ (h ij.1 ij.2)).2
    change d ij ^ 2 ≤ w ij * (β / 2 * t ij) at estimate
    calc
      d ij ^ 2 * ‖C₀ ij‖ ^ 2 * ‖A₀ ij‖ ^ 2
          ≤ (w ij * (β / 2 * t ij)) * ‖C₀ ij‖ ^ 2 * ‖A₀ ij‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right estimate (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have triangle : ‖∑ ij, term ij‖ ≤ ∑ ij, x ij * y ij :=
    (norm_sum_le _ term).trans (Finset.sum_le_sum (fun ij _ => pointwise ij))
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have result := (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans cs
  rw [mw_bracket, mw_anticommutator, mw_double_bracket]
  simpa only [hx, hy, ← Finset.mul_sum, Fintype.sum_prod_type, term, d, t, w, A₀, C₀]
    using result

/-- Gibbs weights with a common positive divisor, including the partition sum. -/
theorem mw_gibbs_bogoliubov [DecidableEq ι] (E : ι → ℝ) (β Z : ℝ)
    (hβ : 0 < β) (hZ : 0 < Z) (A C : Matrix ι ι ℂ) :
    let p := fun i => Real.exp (-β * E i) / Z
    ‖mwAverage p ⁅C,A⁆‖ ^ 2 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re *
      (β/2 * (mwAverage p ⁅C, ⁅diagonal (fun i => (E i : ℂ)), Cᴴ⁆⁆).re) := by
  let p : ι → ℝ := fun i => Real.exp (-β * E i) / Z
  change ‖mwAverage p ⁅C,A⁆‖ ^ 2 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re *
    (β/2 * (mwAverage p ⁅C, ⁅diagonal (fun i => (E i : ℂ)), Cᴴ⁆⁆).re)
  have positive (i : ι) : 0 < p i := div_pos (Real.exp_pos _) hZ
  have log_weight (i : ι) : Real.log (p i) = -β * E i - Real.log Z := by
    rw [show p i = Real.exp (-β * E i) / Z from rfl,
      Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  apply mw_finite_bogoliubov p E β positive hβ _ A C
  intro i j
  rw [Real.log_div (positive i).ne' (positive j).ne', log_weight, log_weight]
  ring

end Coelestis.CriticalPhenomena
