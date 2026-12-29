import CoelestisStatements.CriticalPhenomena.MerminWagnerSquareFixedField
import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinHalfTorus

/-!
# Joint zero-field and volume limit on the spin-half square torus (CP-11)

The logarithmic shell estimate has infrared scale `b + 2q²` before
any comparison between field `b` and mesh spacing `q`. As both
parameters vanish, the infrared sum diverges with no condition on
their relative rates. The square-torus finite Gibbs budget gives
vanishing magnetization on every positive field sequence tending
to zero as the side length tends to infinity.

The spin-half Hamiltonian, finite energy basis and normalization
are those of CP-91. No result for higher spin is used here.
-/

open Filter Set
open scoped Topology

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

/-- The infrared scale is the sum of field and the squared mesh scale,
so a uniform estimate applies on either side of their crossover. -/
theorem mw_square_joint_log_lower (N : ℕ) (q b : ℝ) (hq : 0 < q) (hb : 0 < b)
    (hcut : 1 ≤ q * ((N + 1 : ℕ) : ℝ)) :
    -Real.log (b + 2 * q ^ 2) ≤ 6 * q ^ 2 * merminWagnerSquareModes N q b := by
  sorry

/-- Any joint vanishing field and mesh sequence forces an order parameter
satisfying a uniform square-mesh infrared budget to vanish. -/
theorem mw_square_joint_limit_of_budget (q b m : ℕ → ℝ) (K : ℝ)
    (hq : Tendsto q atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hBudget : ∀ᶠ n in atTop, 0 < q n ∧ 0 < b n ∧
      1 ≤ q n * ((n + 1 : ℕ) : ℝ) ∧
      (m n) ^ 2 * ((q n) ^ 2 * merminWagnerSquareModes n (q n) (b n)) ≤ K) :
    Tendsto m atTop (𝓝 0) := by
  sorry

/-- The Gibbs magnetization of the spin-half square torus vanishes along
every positive field sequence tending to zero as its side grows. -/
theorem mw_square_spin_half_joint_zero_field (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n, MWSquareSpinHalf (n + 1) β (b n) (ιN n)) :
    Tendsto (fun n => mwSquareMagnetization (S n)) atTop (𝓝 0) := by
  sorry

end Coelestis.CriticalPhenomena
