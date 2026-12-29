import CoelestisStatements.Elasticity.EshelbyWeightedConfocalPolynomial
import CoelestisStatements.Elasticity.EshelbyEllipsoidFarField

/-!
# EA-14 · Weighted confocal tails and their bulk density

For positive semiaxes, the positive-part integrand over the nonnegative
parameter half-line agrees with the weighted confocal integral from the
actual cutoff. Its clipped parameter derivative is absolutely integrable
and integrates to minus the corresponding ellipsoidal density, for each
positive integer density power. A lattice-free continuity argument and
the homogeneous confocal bound give spatial decay. The weighted expression
is from Bollimpalli (2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, with
the normalized Newtonian convention. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- Weighted confocal potential with the actual spatially varying cutoff. -/
noncomputable def eshelbyWeightedConfocalPotential (a x : Fin 3 → ℝ) (m : ℕ) : ℝ :=
  eshelbyFixedWeightedConfocalPotential a x m (eshelbyExteriorConfocalParameter a x)

/-- The parameter derivative on positive-deficit layers, extended by zero elsewhere. -/
noncomputable def eshelbyWeightedConfocalClippedDerivative (a x : Fin 3 → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  if 0 < eshelbyConfocalDeficit a x s then
    deriv (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m) s else 0

/-- Clipping on the nonnegative half-line implements the actual cutoff. -/
theorem eshelby_weighted_confocal_clipped_representation (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) :
    let K := fun s => eshelbyConfocalWeight a s * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1)
    IntegrableOn K (Ioi 0) ∧ eshelbyWeightedConfocalPotential a x m =
      (4 * ((m : ℝ) + 1))⁻¹ * ∫ s in Ioi 0, K s := by
  sorry

/-- A single integrable weight majorizes the clipped parameter derivative uniformly in space. -/
theorem eshelby_weighted_confocal_clipped_derivative_bound (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ‖eshelbyWeightedConfocalClippedDerivative a x m s‖ ≤
      ((m : ℝ) + 1 / 2) * (∑ i, (a i ^ 2)⁻¹) * eshelbyConfocalWeight a s := by
  sorry

/-- Parameter integration gives the negative clipped polynomial density. -/
theorem eshelby_weighted_confocal_tail_source (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m) :
    let J := eshelbyWeightedConfocalClippedDerivative a x m
    IntegrableOn J (Ioi 0) ∧
      (∫ s in Ioi 0, J s) = -(max 0 (eshelbyConfocalDeficit a x 0) ^ m) := by
  sorry

/-- The actual weighted confocal potential is continuous and decays at infinity. -/
theorem eshelby_weighted_confocal_regular (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (m : ℕ) :
    Continuous (fun x => eshelbyWeightedConfocalPotential a x m) ∧
      Tendsto (fun x => eshelbyWeightedConfocalPotential a x m) (cocompact (Fin 3 → ℝ)) (𝓝 0) := by
  sorry

end Coelestis.Elasticity
