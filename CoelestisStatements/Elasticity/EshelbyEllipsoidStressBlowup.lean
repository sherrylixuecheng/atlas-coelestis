import CoelestisStatements.Elasticity.EshelbyEllipsoidExteriorCoordinate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # EA-14 · Halfspace limit of the ellipsoid's tested stress -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- The outward conormal of the ellipsoid, scaled by one half of the level gradient. -/
noncomputable def eshelbyEllipsoidConormal (a x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  x i / a i ^ 2

/-- The ellipsoid interface conormal is nonzero for positive semiaxes. -/
theorem eshelby_ellipsoid_conormal_ne_zero (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : eshelbyConfocalLevel a x 0 = 1) : eshelbyEllipsoidConormal a x ≠ 0 := by
  sorry

/-- Rescaled local stress pairings converge to the tested constant halfspace stresses. -/
theorem eshelby_ellipsoid_stress_halfspace_limit (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : eshelbyConfocalLevel a x 0 = 1) (Fm Fp : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hm : Measurable Fm) (hp : Measurable Fp) (hmx : ContinuousAt Fm x) (hpx : ContinuousAt Fp x)
    (φ : (Fin 3 → ℝ) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ z,
      ∑ j : Fin 3, (if eshelbyConfocalLevel a (x + ε • z) 0 ≤ 1 then Fm (x + ε • z) j
        else Fp (x + ε • z) j) * fderiv ℝ φ z (Pi.single j 1))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z, ∑ j : Fin 3,
        (if (∑ k, eshelbyEllipsoidConormal a x k * z k) ≤ 0 then Fm x j else Fp x j) *
          fderiv ℝ φ z (Pi.single j 1))) := by
  sorry

end Coelestis.Elasticity
