import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinLocalStress
import CoelestisStatements.Elasticity.EshelbyEllipsoidStressBlowup

/-! # EA-14 · Classical traction transmission for the actual Kelvin ellipsoid -/

set_option autoImplicit false

open Set WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

/-- Lamé stress computed from the Cartesian Fréchet gradient of a displacement branch. -/
noncomputable def eshelbyLameStressOfBranch (lam μ : ℝ)
    (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  lam * (if i = j then 1 else 0) *
      (∑ k, fderiv ℝ (fun z => u z k) y (Pi.single k 1)) +
    μ * (fderiv ℝ (fun z => u z i) y (Pi.single j 1) +
      fderiv ℝ (fun z => u z j) y (Pi.single i 1))

/-- The actual interior and exterior Kelvin displacements give the same classical traction at the ellipsoid interface. -/
theorem eshelby_ellipsoid_kelvin_classical_traction (a x : Fin 3 → ℝ)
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
        ∀ i : Fin 3,
          (∑ j, eshelbyEllipsoidConormal a x j *
            (eshelbyLameStressOfBranch lam μ um x i j - eshelbyIsotropicEigenstress lam μ E i j)) =
          ∑ j, eshelbyEllipsoidConormal a x j * eshelbyLameStressOfBranch lam μ up x i j := by
  sorry

end Coelestis.Elasticity
