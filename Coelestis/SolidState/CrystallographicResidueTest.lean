import Mathlib

/-!
# SS-03 · Integer congruence test for affine lift closure

Fix the integral matrices of a crystallographic point group. Given
candidate shift numerators and a common positive denominator, an affine
composition closes modulo primitive translations exactly when its
coordinate defects vanish modulo that denominator. Reducing every
numerator modulo the denominator preserves the closure test. This gives
the finite equations for a point-group action in a fixed lattice basis.
Conjugacy reduction and the enumeration across actions are separate.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped BigOperators

/-- An affine composition defect lies in the lattice exactly when all numerator defects are divisible. -/
theorem space_group_residue_integral_iff {G : Type*} [Mul G] {d : ℕ}
    (A : G → Fin d → Fin d → ℤ) (u : G → Fin d → ℤ) (n : ℤ) (hn : n ≠ 0)
    (g h : G) (i : Fin d) :
    (∃ z : ℤ, (u g i : ℚ) / n + (∑ j, (A g i j : ℚ) * ((u h j : ℚ) / n)) -
      (u (g * h) i : ℚ) / n = z) ↔
    n ∣ u g i + (∑ j, A g i j * u h j) - u (g * h) i := by
  let δ := u g i + (∑ j, A g i j * u h j) - u (g * h) i
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hNumerator :
      (u g i : ℚ) / n + (∑ j, (A g i j : ℚ) * ((u h j : ℚ) / n)) -
        (u (g * h) i : ℚ) / n = (δ : ℚ) / n := by
    push_cast [δ]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← add_div, ← sub_div]
  rw [hNumerator]
  constructor
  · rintro ⟨z, hz⟩
    have hc : (δ : ℚ) = (n : ℚ) * z := by
      rw [mul_comm]
      exact (div_eq_iff hnQ).mp hz
    exact ⟨z, by exact_mod_cast hc⟩
  · rintro ⟨z, hz⟩
    have hc : (δ : ℚ) = (n : ℚ) * z := by exact_mod_cast hz
    refine ⟨z, (div_eq_iff hnQ).mpr ?_⟩
    rwa [mul_comm]

/-- Changing numerator representatives modulo n preserves every closure constraint. -/
theorem space_group_residue_test_congr {G : Type*} [Mul G] {d : ℕ}
    (A : G → Fin d → Fin d → ℤ) (u v : G → Fin d → ℤ) (n : ℤ)
    (huv : ∀ g i, u g i ≡ v g i [ZMOD n]) (g h : G) (i : Fin d) :
    (n ∣ u g i + (∑ j, A g i j * u h j) - u (g * h) i) ↔
    (n ∣ v g i + (∑ j, A g i j * v h j) - v (g * h) i) := by
  have hSum : (∑ j, A g i j * u h j) ≡ (∑ j, A g i j * v h j) [ZMOD n] := by
    classical
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj hInd =>
      simp only [Finset.sum_insert hj]
      exact ((huv h j).mul_left _).add hInd
  have hDefect := ((huv g i).add hSum).sub (huv (g * h) i)
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun hu => hDefect.symm.trans hu, fun hv => hDefect.trans hv⟩

end Coelestis.SolidState
