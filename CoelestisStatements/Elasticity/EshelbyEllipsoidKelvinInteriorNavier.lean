import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinInteriorContinuation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# EA-14 · Actual interior Navier equilibrium of the Kelvin ellipsoid

The actual Kelvin volume displacement is smooth in the open ellipsoid
and its symmetric Cartesian gradient is constant. Differentiating the
three index permutations of that gradient identity and using equality
of mixed derivatives gives zero for every Cartesian second derivative.
This yields the homogeneous Lamé Navier equation in the interior,
where the constant eigenstress has zero divergence.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring Set WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

/-- Every interior Cartesian second derivative of the actual Kelvin displacement is zero. -/
theorem eshelby_ellipsoid_kelvin_actual_interior_second_zero (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (hLong : lam + 2 * μ ≠ 0)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hx : eshelbyConfocalLevel a x 0 < 1)
    (i j k : Fin 3) :
    kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j) k x = 0 := by
  sorry

/-- In the open interior, the actual Kelvin volume displacement solves the Lamé Navier equation. -/
theorem eshelby_ellipsoid_kelvin_volume_navier_interior (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) (hLong : lam + 2 * μ ≠ 0)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hx : eshelbyConfocalLevel a x 0 < 1)
    (i : Fin 3) :
    μ * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j) j x) +
    (lam + μ) * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) j) j) i x) = 0 := by
  sorry

end Coelestis.Elasticity
