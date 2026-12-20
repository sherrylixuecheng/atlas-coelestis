import CoelestisStatements.CriticalPhenomena.MerminWagnerGibbs
import CoelestisStatements.CriticalPhenomena.MerminWagnerSquareInfrared
import CoelestisStatements.CriticalPhenomena.MerminWagnerLineFixedField

/-!
# CP-11 · From finite Gibbs operators to a volume-uniform infrared bound

Use a common commutator lower bound, the dispersion upper bound on
the double commutator, and a total transverse intensity budget. These
three model estimates must still be verified for a spin Hamiltonian.
All operators and weights below are in an energy eigenbasis.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix
namespace Coelestis.CriticalPhenomena

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mw_gibbs_mode (p E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < p i) (hβ : 0 < β)
    (h : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (A C : Matrix ι ι ℂ) (m d : ℝ) (hd : 0 < d)
    (hc : |m| ≤ ‖mwAverage p ⁅C,A⁆‖)
    (he : (mwAverage p ⁅C, ⁅diagonal (fun i => (E i : ℂ)), Cᴴ⁆⁆).re ≤ d) :
    m^2 * d⁻¹ ≤ β/2 * (mwAverage p (Aᴴ * A + A * Aᴴ)).re := by
  let intensity := (mwAverage p (Aᴴ * A + A * Aᴴ)).re
  have intensity_nonneg : 0 ≤ intensity := by
    change 0 ≤ (mwAverage p (Aᴴ * A + A * Aᴴ)).re
    rw [mw_anticommutator]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (add_pos (hp i) (hp j)).le (sq_nonneg _)
  rw [← div_eq_mul_inv, div_le_iff₀ hd]
  calc
    m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    _ ≤ ‖mwAverage p ⁅C,A⁆‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc _
    _ ≤ intensity * (β / 2 * (mwAverage p ⁅C, ⁅diagonal (fun i => (E i : ℂ)), Cᴴ⁆⁆).re) :=
      mw_finite_bogoliubov p E β hp hβ h A C
    _ ≤ intensity * (β / 2 * d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (half_pos hβ).le) intensity_nonneg
    _ = _ := by dsimp [intensity]; ring

theorem mw_gibbs_square (p E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < p i) (hβ : 0 < β)
    (h : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (A C : ℕ → ℕ → Matrix ι ι ℂ) (N : ℕ) (m q b K : ℝ)
    (hb : 0 < b)
    (hc : ∀ n ∈ Finset.Icc 1 N, ∀ j ∈ Finset.range n,
      |m| ≤ ‖mwAverage p ⁅C n j,A n j⁆‖)
    (he : ∀ n ∈ Finset.Icc 1 N, ∀ j ∈ Finset.range n,
      (mwAverage p ⁅C n j, ⁅diagonal (fun i => (E i : ℂ)), (C n j)ᴴ⁆⁆).re ≤
        b + 2 * (1 - Real.cos (q*n)) + 2 * (1 - Real.cos (q*j)))
    (hs : q^2 * (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n,
      (mwAverage p ((A n j)ᴴ * A n j + A n j * (A n j)ᴴ)).re) ≤ K) :
    m^2 * (q^2 * merminWagnerSquareModes N q b) ≤ β/2 * K := by
  have modes :
      m ^ 2 * merminWagnerSquareModes N q b ≤
        (β / 2) * (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n,
          (mwAverage p ((A n j)ᴴ * A n j + A n j * (A n j)ᴴ)).re) := by
    unfold merminWagnerSquareModes
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro j hj
    have hd : 0 < b + 2 * (1 - Real.cos (q * n)) + 2 * (1 - Real.cos (q * j)) := by
      linarith [Real.cos_le_one (q * n), Real.cos_le_one (q * j)]
    exact mw_gibbs_mode p E β hp hβ h _ _ m _ hd (hc n hn j hj) (he n hn j hj)
  calc
    _ = q ^ 2 * (m ^ 2 * merminWagnerSquareModes N q b) := by ring
    _ ≤ q ^ 2 * ((β / 2) * (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n,
          (mwAverage p ((A n j)ᴴ * A n j + A n j * (A n j)ᴴ)).re)) :=
      mul_le_mul_of_nonneg_left modes (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hs (half_pos hβ).le

theorem mw_gibbs_line (p E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < p i) (hβ : 0 < β)
    (h : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (A C : ℕ → Matrix ι ι ℂ) (N : ℕ) (m q b K : ℝ)
    (hq : 0 < q) (hb : 0 < b) (hf : q ≤ Real.sqrt b / 2) (hu : Real.sqrt b ≤ q*N)
    (hc : ∀ n ∈ Finset.Icc 1 N, |m| ≤ ‖mwAverage p ⁅C n,A n⁆‖)
    (he : ∀ n ∈ Finset.Icc 1 N,
      (mwAverage p ⁅C n, ⁅diagonal (fun i => (E i : ℂ)), (C n)ᴴ⁆⁆).re ≤
        b + 2 * (1 - Real.cos (q*n)))
    (hs : q * (∑ n ∈ Finset.Icc 1 N,
      (mwAverage p ((A n)ᴴ * A n + A n * (A n)ᴴ)).re) ≤ K) :
    m^2 ≤ 4 * (β/2 * K) * Real.sqrt b := by
  have modes : m ^ 2 * (∑ n ∈ Finset.Icc 1 N, (b + 2 * (1 - Real.cos (q * n)))⁻¹) ≤ (β / 2) *
      (∑ n ∈ Finset.Icc 1 N, (mwAverage p ((A n)ᴴ * A n + A n * (A n)ᴴ)).re) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hd : 0 < b + 2 * (1 - Real.cos (q * n)) := by
      linarith [Real.cos_le_one (q * n)]
    exact mw_gibbs_mode p E β hp hβ h _ _ m _ hd (hc n hn) (he n hn)
  have budget : m ^ 2 * merminWagnerLineResolvent N q b ≤ β / 2 * K := by
    unfold merminWagnerLineResolvent
    calc
      _ = q * (m ^ 2 * (∑ n ∈ Finset.Icc 1 N, (b + 2 * (1 - Real.cos (q * n)))⁻¹)) := by ring
      _ ≤ q * ((β / 2) *
          (∑ n ∈ Finset.Icc 1 N, (mwAverage p ((A n)ᴴ * A n + A n * (A n)ᴴ)).re)) :=
        mul_le_mul_of_nonneg_left modes hq.le
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hs (half_pos hβ).le
  exact merminWagner_line_fixed_field_order N q b m _ hq hb hf hu budget

end Coelestis.CriticalPhenomena
