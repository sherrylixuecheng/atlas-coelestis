import Mathlib

/-!
# CP-11 · Divergence of the normalized one-dimensional mesh

The first nonzero mode of the periodic lattice Laplacian alone
gives an inverse-field lower bound of order 1/q after multiplying
by the mesh width q, when the field is at most q². The result
provides the discrete infrared step in dimension one. Relating
the estimate to a finite-chain magnetization requires the
Bogoliubov inequality and the model commutators.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

theorem mermin_wagner_line_mesh_bound (N : ℕ) (hN : 0 < N) (q b : ℝ)
    (hq : 0 < q) (hb : 0 < b) (hbq : b ≤ q ^ 2) :
    (2 * q)⁻¹ ≤
      q * ∑ j ∈ Finset.Icc 1 N, (b + 2 * (1 - Real.cos (q * j)))⁻¹ := by
  have hpos (j : ℕ) : 0 < b + 2 * (1 - Real.cos (q * j)) := by
    linarith [Real.cos_le_one (q * j)]
  have hmode : b + 2 * (1 - Real.cos q) ≤ 2 * q ^ 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := q)]
  have hinv := (inv_le_inv₀ (by positivity : 0 < 2 * q ^ 2)
    (by simpa using hpos 1)).mpr hmode
  calc
    _ = q * (2 * q ^ 2)⁻¹ := by field_simp [hq.ne'] <;> ring
    _ ≤ q * (b + 2 * (1 - Real.cos q))⁻¹ := mul_le_mul_of_nonneg_left hinv hq.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hq.le
      have h := Finset.single_le_sum
        (f := fun j : ℕ => (b + 2 * (1 - Real.cos (q * j)))⁻¹)
        (fun j _ => (inv_pos.mpr (hpos j)).le)
        (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
      simpa using h

end Coelestis.CriticalPhenomena