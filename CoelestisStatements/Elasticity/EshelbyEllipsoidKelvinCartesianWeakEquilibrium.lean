import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinWeakEquilibrium

/-! # EA-14 · Weak equilibrium in Cartesian coordinates -/

set_option autoImplicit false

open MeasureTheory WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

/-- The actual Kelvin volume field obeys weak Lamé equilibrium against compactly supported Cartesian tests. -/
theorem eshelby_ellipsoid_kelvin_weak_equilibrium_cartesian (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (E : Fin 3 → Fin 3 → ℝ) (i : Fin 3) (φ : (Fin 3 → ℝ) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    μ * (∑ j : Fin 3, ∫ x : Fin 3 → ℝ,
      fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x (Pi.single j 1) *
        eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) i) +
    (lam + μ) * (∑ j : Fin 3, ∫ x : Fin 3 → ℝ,
      fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x (Pi.single j 1) *
        eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) j) =
      -∑ k : Fin 3, eshelbyIsotropicEigenstress lam μ E i k *
        ∫ y in {y | eshelbyConfocalLevel a y 0 ≤ 1}, fderiv ℝ φ y (Pi.single k 1) := by
  sorry

end Coelestis.Elasticity
