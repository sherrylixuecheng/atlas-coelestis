import CoelestisShared.Graetz.NusseltEnclosure
import CoelestisStatements.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-19 · Enclosing the limiting circular-tube Nusselt number (part of CE-10)

Compare a positive radial mode to two integer polynomials P in r².
Their coefficients start at 10⁹. Round the recurrence
4(j+1)² a_{j+1} = −q(a_j−a_{j−1}) down for the lower test and up
for the upper, then set the last coefficient by P(1)=0. Factor both
P and its signed residual using r and 1−r². Rolle's theorem on the
flux Wronskian gives the enclosure without a Rayleigh minimum assumption.
The existence of the positive mode and completeness are separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set
namespace Coelestis.ChemicalEngineering

/-- Integer polynomial certificate at 7313/1000. -/
theorem graetz_lower_certificate :
    ∃ P K D : ℝ → ℝ, Continuous P ∧ Continuous K ∧ K 0 = 0 ∧ P 1 = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r ∧
        0 < P r ∧ D r + 7313/1000 * graetzRadialWeight r * P r < 0 := by
  sorry

/-- Integer polynomial certificate at 7314/1000. -/
theorem graetz_upper_certificate :
    ∃ P K D : ℝ → ℝ, Continuous P ∧ Continuous K ∧ K 0 = 0 ∧ P 1 = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r ∧
        0 < P r ∧ 0 < D r + 7314/1000 * graetzRadialWeight r * P r := by
  sorry

/-- The wall and axis conditions give an interior point of zero
Wronskian derivative for each comparison polynomial. -/
theorem graetz_comparison_point (R J P K D : ℝ → ℝ) (q : ℝ)
    (hR : Continuous R) (hJ : Continuous J) (hP : Continuous P) (hK : Continuous K)
    (hj : J 0 = 0) (hk : K 0 = 0) (hr : R 1 = 0) (hp : P 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * graetzRadialWeight r * R r) r)
    (ht : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r) :
    ∃ r ∈ Ioo (0 : ℝ) 1, R r * (D r + q * graetzRadialWeight r * P r) = 0 := by
  sorry

/-- For q = λ₀², the downstream coefficient q/2 rounds to 3.657. -/
theorem graetz_nusselt_enclosure (R J : ℝ → ℝ) (q : ℝ)
    (hR : Continuous R) (hJ : Continuous J) (hj : J 0 = 0) (hr : R 1 = 0)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * graetzRadialWeight r * R r) r) :
    3.6565 < q/2 ∧ q/2 < 3.657 := by
  sorry

end Coelestis.ChemicalEngineering
