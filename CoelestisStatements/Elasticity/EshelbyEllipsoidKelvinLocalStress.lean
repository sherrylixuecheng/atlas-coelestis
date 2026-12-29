import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinWeakStress
import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinInteriorContinuation
import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinExteriorTrace

/-! # EA-14 · Weak balance of the actual interior and exterior Lamé stresses -/

set_option autoImplicit false

open MeasureTheory Set WithLp
open scoped ContDiff

noncomputable section
open scoped Classical

namespace Coelestis.Elasticity

/-- The phase-wise actual Lamé stress, including the interior eigenstress, is weakly divergence-free near each interface point. -/
theorem eshelby_ellipsoid_kelvin_local_stress_equilibrium (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ x ∈ U ∧
      ∃ um up : (Fin 3 → ℝ) → (Fin 3 → ℝ),
        ContDiffOn ℝ 2 um U ∧ ContDiffOn ℝ 2 up U ∧
        (∀ y ∈ U, eshelbyConfocalLevel a y 0 < 1 →
          um y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y)) ∧
        (∀ y ∈ U, 1 < eshelbyConfocalLevel a y 0 →
          up y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y)) ∧
        ∀ (φ : (Fin 3 → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
          ∀ i : Fin 3,
          let K := {y | eshelbyConfocalLevel a y 0 ≤ 1}
          let G (r j : Fin 3) (y : Fin 3 → ℝ) :=
            if y ∈ K then fderiv ℝ (fun z => um z r) y (Pi.single j 1)
            else fderiv ℝ (fun z => up z r) y (Pi.single j 1)
          (∑ j : Fin 3, ∫ y,
            (lam * (if i = j then 1 else 0) * (∑ k : Fin 3, G k k y) +
                μ * (G i j y + G j i y) - K.indicator (fun _ => eshelbyIsotropicEigenstress lam μ E i j) y) *
              fderiv ℝ φ y (Pi.single j 1)) = 0 := by
  sorry

end Coelestis.Elasticity
