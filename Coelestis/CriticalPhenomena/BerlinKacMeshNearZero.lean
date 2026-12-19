import Mathlib

/-!
# CP-19 · Uniform near-zero estimate for the three-dimensional mesh

On the wedge where the first coordinate is maximal, shell n has n²
mesh points with the two shorter coordinates in [0,n). A lattice
gap bounded below by c(qn)² gives a total contribution at most
qN/c under the three-dimensional mesh-volume weight q³. This controls
the singular Riemann sum near zero in the wedge. The full thermodynamic
free energy needs the remaining wedges and the saddle-point limit.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

noncomputable def berlinKacWedgeSum (N : ℕ) (q : ℝ) (gap : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  q ^ 3 * ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
    (gap n j k)⁻¹

theorem berlinKac_wedge_near_zero (N : ℕ) (q c : ℝ) (hq : 0 < q) (hc : 0 < c)
    (gap : ℕ → ℕ → ℕ → ℝ)
    (hgap : ∀ n ∈ Finset.Icc 1 N, ∀ j < n, ∀ k < n, c * (q * n) ^ 2 ≤ gap n j k) :
    berlinKacWedgeSum N q gap ≤ q * N / c := by
  have hsum (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (gap n j k)⁻¹) ≤
        (c * q ^ 2)⁻¹ := by
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp (Finset.mem_Icc.mp hn).1)
    have hb : 0 < c * (q * (n : ℝ)) ^ 2 := by positivity
    calc
      _ ≤ ∑ _j ∈ Finset.range n, ∑ _k ∈ Finset.range n, (c * (q * (n : ℝ)) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun k hk => ?_))
        have h := hgap n hn j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
        exact (inv_le_inv₀ (hb.trans_le h) hb).2 h
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hq.ne', hc.ne', hpos.ne'] <;> ring
  unfold berlinKacWedgeSum
  calc
    _ ≤ q ^ 3 * ∑ _n ∈ Finset.Icc 1 N, (c * q ^ 2)⁻¹ := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum) (by positivity)
    _ = _ := by
      simp [Nat.card_Icc, nsmul_eq_mul]
      field_simp [hc.ne', hq.ne'] <;> ring

end Coelestis.CriticalPhenomena
