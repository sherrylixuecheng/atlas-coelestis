import Mathlib

/-!
# CP-11 · Logarithmic infrared divergence of a finite square mesh

Use one triangular set of nonzero square-lattice momentum modes.
For a momentum step q and field at most q², the inverse regularized
lattice Laplacian on these modes has a harmonic lower bound. This
is the discrete two-dimensional infrared estimate in the regime where
the field is of the order of one squared momentum step. The spin
commutator inequality relating the sum to magnetization is separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

noncomputable def merminWagnerSquareModes (N : ℕ) (q h : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n,
    (h + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)))⁻¹

theorem merminWagner_square_log_lower (N : ℕ) (q h : ℝ)
    (hq : 0 < q) (hh : 0 < h) (hfield : h ≤ q ^ 2) :
    Real.log (N + 1 : ℕ) / (3 * q ^ 2) ≤ merminWagnerSquareModes N q h := by
  have hc : 0 < 3 * q ^ 2 := by positivity
  have hsum :
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) / (3 * q ^ 2) ≤
        merminWagnerSquareModes N q h := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    have hN : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hn).1)
    have h₀ : 0 < 3 * q ^ 2 * (n : ℝ) ^ 2 := by positivity
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        (3 * q ^ 2 * (n : ℝ) ^ 2)⁻¹ ≤
          (h + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)))⁻¹ := by
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hqj : 0 ≤ q * (j : ℝ) := by positivity
      have hmulj : q * (j : ℝ) ≤ q * n := mul_le_mul_of_nonneg_left hj' hq.le
      have hmuln : q ≤ q * n := by simpa using mul_le_mul_of_nonneg_left hn' hq.le
      have hsqj := pow_le_pow_left₀ hqj hmulj 2
      have hsqn := pow_le_pow_left₀ hq.le hmuln 2
      have hcosn := Real.one_sub_sq_div_two_le_cos (x := q * n)
      have hcosj := Real.one_sub_sq_div_two_le_cos (x := q * j)
      have hp : 0 < h + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)) := by
        linarith [Real.cos_le_one (q * n), Real.cos_le_one (q * j)]
      apply (inv_le_inv₀ h₀ hp).2
      nlinarith only [hfield, hsqj, hsqn, hcosn, hcosj]
    have hsumN := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsumN
    convert hsumN using 1
    field_simp [hq.ne', hN.ne'] <;> ring
  have hlog := log_add_one_le_harmonic N
  rw [harmonic_eq_sum_Icc] at hlog
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  exact (div_le_div_of_nonneg_right hlog hc.le).trans hsum

theorem merminWagnerSquareModes_nonneg (N : ℕ) (q h : ℝ)
    (hh : 0 < h) : 0 ≤ merminWagnerSquareModes N q h := by
  unfold merminWagnerSquareModes
  apply Finset.sum_nonneg
  intro n hn
  apply Finset.sum_nonneg
  intro j hj
  apply inv_nonneg.mpr
  have hcosn : Real.cos (q * n) ≤ 1 := Real.cos_le_one _
  have hcosj : Real.cos (q * j) ≤ 1 := Real.cos_le_one _
  linarith

end Coelestis.CriticalPhenomena
