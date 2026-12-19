import CoelestisStatements.CriticalPhenomena.BerlinKacFiniteSaddle
import Mathlib

/-!
# CP-19 · Condensation of the finite spherical zero mode

Split the finite saddle equation into its unique zero mode and positive
modes. When the zero-mass excited resolvent density is strictly below
the inverse temperature, the zero-mode density is at least the gap
between the two densities and the saddle mass is at most of order
inverse volume. The error from replacing the excited resolvent by its
massless value is controlled by the sum of the squared inverse gaps.
This supplies a finite-size step toward the thermodynamic criterion.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- Low-temperature finite saddle with a single zero mode. -/
theorem berlinKac_zero_mode_condenses {ι : Type*} [Fintype ι] [DecidableEq ι]
    (gap : ι → ℝ) (z : ι) (β m δ : ℝ)
    (hm : 0 < m) (hδ : 0 < δ) (hz : gap z = 0)
    (hgap : ∀ i ≠ z, 0 < gap i)
    (hsaddle : berlinKacResolvent gap m = (Fintype.card ι : ℝ) * β)
    (hdeficit : (∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤ (Fintype.card ι : ℝ) * (β - δ)) :
    (Fintype.card ι : ℝ) * δ ≤ m⁻¹ ∧
      m ≤ ((Fintype.card ι : ℝ) * δ)⁻¹ ∧
      m⁻¹ - ((Fintype.card ι : ℝ) * β - ∑ i ∈ Finset.univ.erase z, (gap i)⁻¹) ≤
        m * ∑ i ∈ Finset.univ.erase z, (gap i)⁻¹ ^ 2 := by
  sorry

end Coelestis.CriticalPhenomena
