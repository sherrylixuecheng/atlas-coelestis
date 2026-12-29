import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinCartesianWeakEquilibrium
import CoelestisStatements.Elasticity.EshelbyEllipsoidWeakCoordinateDerivative
import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinContinuity

/-! # EA-14 · Weak Lamé stress balance for the physical Kelvin volume field -/

set_option autoImplicit false

open MeasureTheory Set WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

/-- For the actual Kelvin field, classical phase gradients on the test support give the weak Lamé stress pairing. -/
theorem eshelby_ellipsoid_kelvin_weak_stress_pairing (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) (i : Fin 3)
    (φ : (Fin 3 → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (G : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hG : ∀ r j k : Fin 3, Integrable (fun x => G r j x * fderiv ℝ φ x (Pi.single k 1)))
    (hDer : ∀ (r j : Fin 3) (q : Fin 2 → ℝ) (t : ℝ),
      (j.insertNth t q : Fin 3 → ℝ) ∈ tsupport φ → eshelbyConfocalLevel a (j.insertNth t q) 0 ≠ 1 →
      HasDerivAt (fun s => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E
        (toLp 2 (j.insertNth s q : Fin 3 → ℝ)) r) (G r j (j.insertNth t q)) t) :
    (∑ j : Fin 3, ∫ x,
      (lam * (if i = j then 1 else 0) * (∑ k : Fin 3, G k k x) + μ * (G i j x + G j i x)) *
        fderiv ℝ φ x (Pi.single j 1)) =
      ∑ j : Fin 3, eshelbyIsotropicEigenstress lam μ E i j *
        ∫ y in {y | eshelbyConfocalLevel a y 0 ≤ 1}, fderiv ℝ φ y (Pi.single j 1) := by
  sorry

end Coelestis.Elasticity
