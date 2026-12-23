import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-!
# EA-63 · Rayleigh surface-wave speed from the secular equation (EA-?? · proposed)

Setting and assumptions: a homogeneous isotropic linear-elastic half-space with longitudinal
speed `c_L > 0` and transverse speed `c_T = κ c_L`, `0 < κ < 1`, so `κ² ∈ (0, 1)`. Write
`ξ = c_R² / c_T²` for the squared surface-wave speed in units of `c_T²`.
Version: assumption-based. The traction-free condition for a wave decaying into the solid,
`(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))` for `0 < ξ < 1`, is the starting point; its derivation from
the half-space wave equations is a separate proposition and is not proved here. The squared
(rationalized) form is the cubic `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`.
Results: (i) `R` has exactly one root in `(0, 1)`; (ii) on `(0, 1)` a root of `R` is the same as
a solution of the unsquared secular equation; (iii) with `c_T = κ c_L` there is exactly one
speed `c_R` with `0 < c_R < c_T` and `R(c_R² / c_T²) = 0`, and `c_T < c_L`.
The hypothesis `0 < κ²` is the physical range; the algebra below only uses `κ² < 1`.
Proof sketch: `R(0) = −16(1 − κ²) < 0 < 1 = R(1)` gives a root by the intermediate value
theorem. Uniqueness is strict concavity (`R'' = 6ξ − 16 < 0` on `(0, 1)`) in divided-difference
form: for roots `r₁ < r₂ < 1`, `(r₂ − r₁)((1 − r₂)(1 − r₁)(7 − r₁ − r₂) + 1)
= (1 − r₁)R(r₂) − (1 − r₂)R(r₁) = 0`, impossible. Squaring uses
`(2 − ξ)⁴ − 16(1 − ξ)(1 − κ²ξ) = ξ R(ξ)` with `ξ > 0` and both sides nonnegative.
Not covered: the derivation of the secular equation from the Navier equations with a
traction-free surface, the displacement field, roots outside `(0, 1)` (leaky waves), and
anisotropic or layered media.
Source: Lord Rayleigh, "On waves propagated along the plane surface of an elastic solid",
Proc. London Math. Soc. s1-17 (1885) 4–11, DOI 10.1112/plms/s1-17.1.4.
Catalogue id: EA-?? (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- Squared Rayleigh function `R(ξ) = ξ³ − 8ξ² + 8(3 − 2κ²)ξ − 16(1 − κ²)`. The argument `κ2`
stands for `κ² = c_T² / c_L²` and `ξ` for `c_R² / c_T²`. -/
noncomputable def rayleighCubic (κ2 ξ : ℝ) : ℝ :=
  ξ ^ 3 - 8 * ξ ^ 2 + 8 * (3 - 2 * κ2) * ξ - 16 * (1 - κ2)

/-- (i) For `κ² ∈ (0, 1)` the squared Rayleigh function has exactly one root in `(0, 1)`. -/
theorem rayleigh_existsUnique_root (κ2 : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! ξ : ℝ, ξ ∈ Set.Ioo (0 : ℝ) 1 ∧ rayleighCubic κ2 ξ = 0 := by
  sorry

/-- (ii) On `(0, 1)`, a root of the squared Rayleigh function is exactly a solution of the
unsquared secular equation `(2 − ξ)² = 4 √((1 − ξ)(1 − κ² ξ))`. -/
theorem rayleigh_secular_iff (κ2 ξ : ℝ) (hκ : κ2 ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) :
    rayleighCubic κ2 ξ = 0 ↔ (2 - ξ) ^ 2 = 4 * Real.sqrt ((1 - ξ) * (1 - κ2 * ξ)) := by
  sorry

/-- (iii) With `c_T = κ c_L`, `0 < κ < 1`, `c_L > 0`: `c_T < c_L`, and there is exactly one speed
`c_R` with `0 < c_R < c_T` whose ratio `ξ = c_R² / c_T²` is a root of the squared Rayleigh
function; hence `0 < c_R < c_T < c_L`. -/
theorem rayleigh_speed_order (κ cL cT : ℝ) (hκpos : 0 < κ) (hκlt : κ < 1) (hcL : 0 < cL)
    (hcT : cT = κ * cL) :
    cT < cL ∧ ∃! cR : ℝ, 0 < cR ∧ cR < cT ∧ rayleighCubic (κ ^ 2) (cR ^ 2 / cT ^ 2) = 0 := by
  sorry

end Coelestis.Elasticity
