import Mathlib

/-!
# SS-03 · Finite-denominator representatives of crystallographic shifts

For a finite point group with arbitrary chosen affine lift shifts, assume
their composition defects lie in the translation lattice. Changing origin
by the average shift makes each new shift a lattice vector divided by
the point-group order. In a primitive lattice basis, its coordinates
modulo lattice translations therefore have representatives with numerators
from 0 to |G|−1. This reduces the possible shifts for a fixed integral
action to a finite search. Conjugacy identification and enumeration are
separate.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped BigOperators

/-- A single origin change bounds the denominators of all affine shift representatives. -/
theorem space_group_shift_denominator {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] (A : G → V →ₗ[ℚ] V) (u : G → V) (L : AddSubgroup V)
    (hDefect : ∀ g h, u g + A g (u h) - u (g * h) ∈ L) :
    ∃ p : V, ∀ g, (Fintype.card G : ℚ) • (u g + A g p - p) ∈ L := by
  let total := ∑ h, u h
  let n : ℚ := Fintype.card G
  have hn : n ≠ 0 := by
    have h : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    change (Fintype.card G : ℚ) ≠ 0
    exact_mod_cast h.ne'
  refine ⟨n⁻¹ • total, fun g => ?_⟩
  have hShift : (∑ h, u (g * h)) = total := Equiv.sum_comp (Equiv.mulLeft g) u
  have hSum : (∑ h : G, (u g + A g (u h) - u (g * h))) =
      n • u g + A g total - total := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hShift]
    simp only [total, n, Finset.sum_const, Finset.card_univ, map_sum,
      Nat.cast_smul_eq_nsmul]
  change n • (u g + A g (n⁻¹ • total) - n⁻¹ • total) ∈ L
  simp only [map_smul, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hn, one_smul]
  rw [← hSum]
  exact L.sum_mem fun h _ => hDefect g h

/-- A rational coordinate with denominator dividing n has a residue numerator in Fin n. -/
theorem space_group_shift_residue (n : ℕ) (hn : 0 < n) (q : ℚ) (k : ℤ)
    (hq : (n : ℚ) * q = (k : ℚ)) :
    ∃ j : Fin n, ∃ z : ℤ, q = (j.val : ℚ) / n + z := by
  let r := k % (n : ℤ)
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hnZ.ne'
  have hrn : r < n := Int.emod_lt_of_pos _ hnZ
  have hrCast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr₀
  have hrFin : r.toNat < n := by omega
  refine ⟨⟨r.toNat, hrFin⟩, k / (n : ℤ), ?_⟩
  have hEuclid : (r : ℚ) + (n : ℚ) * ((k / (n : ℤ) : ℤ) : ℚ) = (k : ℚ) := by
    exact_mod_cast Int.emod_add_mul_ediv k (n : ℤ)
  have hrRat : (r.toNat : ℚ) = (r : ℚ) := by exact_mod_cast hrCast
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  change q = (r.toNat : ℚ) / n + ((k / (n : ℤ) : ℤ) : ℚ)
  apply (mul_left_cancel₀ hnQ)
  rw [hq, hrRat, mul_add, mul_div_cancel₀ _ hnQ]
  exact hEuclid.symm

end Coelestis.SolidState
