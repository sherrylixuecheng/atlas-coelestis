import Coelestis.Bonding.HeitlerLondon

/-! Independent numerical check of the two symmetry energies and ordering. -/
namespace Coelestis.Bonding
open scoped Matrix
example : ((0:ℝ)^2 < 1) ∧ ((2:ℝ) + (-1)) / (1 + 0^2) = 1 ∧
    ((2:ℝ) - (-1)) / (1 - 0^2) = 3 := by norm_num
example : ((2:ℝ) + (-1)) / (1 + 0^2) < ((2:ℝ) - (-1)) / (1 - 0^2) := by norm_num

/-- Instantiate both symmetry eigenpairs at the same known-answer parameters. -/
example : lcaoTwoSiteMatrix 2 (-1) *ᵥ ![1, 1] =
    (1 : ℝ) • (lcaoTwoSiteMatrix 1 0 *ᵥ ![1, 1]) ∧
    lcaoTwoSiteMatrix 2 (-1) *ᵥ ![1, -1] =
    (3 : ℝ) • (lcaoTwoSiteMatrix 1 0 *ᵥ ![1, -1]) := by
  have h := heitler_london_eigenpairs 2 (-1) 0 (by norm_num)
  norm_num at h ⊢
  exact h

example : ((2 : ℝ) + (-1)) / (1 + 0^2) < ((2 : ℝ) - (-1)) / (1 - 0^2) := by
  apply (heitler_london_order 2 (-1) 0 (by norm_num)).2
  norm_num
/-- Non-orthogonal orbitals, `S = 1/2` (`S² = 1/4`), with `J = 2` and a positive exchange
integral `K = 1/4`. The symmetric level `(J + K)/(1 + S²) = 9/5` lies below the antisymmetric
level `(J − K)/(1 − S²) = 7/3` because `K < S² J = 1/2`; with `S = 0` the same `K > 0` would reverse
the order, so the overlap dependence is exercised. -/
example : ((2 : ℝ) + 1 / 4) / (1 + (1 / 2) ^ 2) < ((2 : ℝ) - 1 / 4) / (1 - (1 / 2) ^ 2) := by
  apply (heitler_london_order 2 (1 / 4) (1 / 2) (by norm_num)).2
  norm_num

/-- Known answers at the same parameters: the generalized eigenvalues are `9/5` and `7/3`. -/
example : lcaoTwoSiteMatrix 2 (1 / 4) *ᵥ ![1, 1] =
    (9 / 5 : ℝ) • (lcaoTwoSiteMatrix 1 (1 / 4) *ᵥ ![1, 1]) ∧
    lcaoTwoSiteMatrix 2 (1 / 4) *ᵥ ![1, -1] =
    (7 / 3 : ℝ) • (lcaoTwoSiteMatrix 1 (1 / 4) *ᵥ ![1, -1]) := by
  have h := heitler_london_eigenpairs 2 (1 / 4) (1 / 2) (by norm_num)
  norm_num at h ⊢
  exact h
end Coelestis.Bonding
