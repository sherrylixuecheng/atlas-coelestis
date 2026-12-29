import CoelestisShared.Graetz.NusseltEnclosure
import Coelestis.ChemicalEngineering.GraetzSturmOrthogonality

/-!
# CE-19 · Enclosing the first radial Graetz mode coefficient

Compare a positive radial mode to two integer polynomials P in r².
Their coefficients start at 10⁹. Round the recurrence
4(j+1)² a_{j+1} = −q(a_j−a_{j−1}) down for the lower test and up
for the upper, then set the last coefficient by P(1)=0. Factor both
P and its signed residual using r and 1−r². A single finite-sum construction
gives the flux and its derivative for both polynomials. At an interior
point where the flux Wronskian derivative vanishes, solve the residual
equation for q and use its sign at each certificate parameter. The result
assumes a positive regular radial mode. Existence and the expansion
needed to identify the downstream Nusselt limit are separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set
namespace Coelestis.ChemicalEngineering

/-- Integer polynomial certificate at 7313/1000. -/
theorem graetz_lower_certificate :
    ∃ P K D : ℝ → ℝ, Continuous P ∧ Continuous K ∧ K 0 = 0 ∧ P 1 = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r ∧
        0 < P r ∧ D r + 7313/1000 * graetzRadialWeight r * P r < 0 :=
  graetz_lower_certificate_shared

/-- Integer polynomial certificate at 7314/1000. -/
theorem graetz_upper_certificate :
    ∃ P K D : ℝ → ℝ, Continuous P ∧ Continuous K ∧ K 0 = 0 ∧ P 1 = 0 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r ∧
        0 < P r ∧ 0 < D r + 7314/1000 * graetzRadialWeight r * P r :=
  graetz_upper_certificate_shared

/-- The wall and axis conditions give an interior point of zero
Wronskian derivative for each comparison polynomial. -/
theorem graetz_comparison_point (R J P K D : ℝ → ℝ) (q : ℝ)
    (hR : Continuous R) (hJ : Continuous J) (hP : Continuous P) (hK : Continuous K)
    (hj : J 0 = 0) (hk : K 0 = 0) (hr : R 1 = 0) (hp : P 1 = 0)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * graetzRadialWeight r * R r) r)
    (ht : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P (K r / r) r ∧ HasDerivAt K (D r) r) :
    ∃ r ∈ Ioo (0 : ℝ) 1, R r * (D r + q * graetzRadialWeight r * P r) = 0 :=
  graetz_comparison_point_shared R J P K D q hR hJ hP hK hj hk hr hp he ht

/-- For q = λ₀² of a positive regular radial mode, q/2 rounds to 3.657. -/
theorem graetz_nusselt_enclosure (R J : ℝ → ℝ) (q : ℝ)
    (hR : Continuous R) (hJ : Continuous J) (hj : J 0 = 0) (hr : R 1 = 0)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r)
    (he : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * graetzRadialWeight r * R r) r) :
    3.6565 < q/2 ∧ q/2 < 3.657 :=
  graetz_nusselt_enclosure_shared R J q hR hJ hj hr hpos he

end Coelestis.ChemicalEngineering
