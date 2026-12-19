import Coelestis.CriticalPhenomena.PlanarXYDiamond

/-! CP-22 · Lattice tips, the common corner, and a comparison witness. -/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : (planarXYDiamond 1).card = 8 := by decide

example : (0, -4) ∈ planarXYDiamond 2 ∧ (2, 2) ∈ planarXYDiamond 2 ∧
    (1, 1) ∉ planarXYDiamond 2 := by decide

example : planarXYRadius (0, 0) (-2, 2) = 2 := by decide

example (x y : ℤ × ℤ) (hne : x ≠ y) : 1 / (8 * (planarXYRadius x y : ℝ)) ≤ 1 := by
  refine planarXY_lower_from_diamond (fun _ _ => 1) ?_ ?_ ?_ x y hne
  · intro n hn
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, planarXYDiamond_card]
    exact_mod_cast (show 1 ≤ 8 * n by omega)
  · intros
    exact le_rfl
  · intros
    exact le_rfl

end Coelestis.CriticalPhenomena
