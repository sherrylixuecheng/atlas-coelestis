import CoelestisStatements.Elasticity.EshelbyEllipsoidWeakPoisson

/-! # EA-14 · Weak coordinate differentiation through the ellipsoid interface -/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

/-- A continuous field with phase-wise coordinate derivatives has no interface term in one weak derivative. -/
theorem eshelby_ellipsoid_piecewise_weak_coordinate_derivative (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (i : Fin 3) (f g φ : (Fin 3 → ℝ) → ℝ)
    (hf : Continuous f) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hg : Integrable (fun x => g x * φ x))
    (hDer : ∀ (q : Fin 2 → ℝ) (t : ℝ), (i.insertNth t q : Fin 3 → ℝ) ∈ tsupport φ →
      eshelbyConfocalLevel a (i.insertNth t q) 0 ≠ 1 →
      HasDerivAt (fun s => f (i.insertNth s q)) (g (i.insertNth t q)) t) :
    (∫ x, f x * fderiv ℝ φ x (Pi.single i 1)) = -(∫ x, g x * φ x) := by
  sorry

end Coelestis.Elasticity
