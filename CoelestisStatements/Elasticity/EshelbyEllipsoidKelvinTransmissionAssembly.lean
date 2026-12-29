import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinTraction
import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinInteriorNavier
import CoelestisStatements.Elasticity.EshelbyKelvinExteriorNavier

/-!
# EA-14 · Equal-modulus Eshelby ellipsoid transmission for the actual Kelvin field

The carrier is a centered ellipsoid in principal-axis Cartesian
coordinates with three positive semiaxes, including repeated axes.
The same isotropic Lamé constants apply in the inclusion and the
infinite matrix. The eigenstrain (E) is constant, with arbitrary
symmetric components in the physical model. The actual Kelvin dipole
volume displacement is continuous globally and smooth on each open
phase. Its interior strain is uniform, each phase obeys the pointwise
Navier equation, and the interior effective stress and exterior stress
give equal outward traction at every interface point. This formulation
concerns the specified volume field and its classical transmission.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring Set WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

/-- Uniform interior strain and classical transmission for the actual equal-modulus Kelvin ellipsoid. -/
theorem eshelby_ellipsoid_kelvin_strong_transmission (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    let u (x : Fin 3 → ℝ) := eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x)
    Continuous u ∧
    ContDiffOn ℝ ∞ u {x | eshelbyConfocalLevel a x 0 < 1} ∧
    ContDiffOn ℝ ∞ u {x | 1 < eshelbyConfocalLevel a x 0} ∧
    (∃ S : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) ∧
      ∀ x : Fin 3 → ℝ, eshelbyConfocalLevel a x 0 < 1 → ∀ i j,
        (kelvinPartial (fun y => u y i) j x + kelvinPartial (fun y => u y j) i x) / 2 = S i j) ∧
    (∀ x : Fin 3 → ℝ, eshelbyConfocalLevel a x 0 < 1 ∨ 1 < eshelbyConfocalLevel a x 0 →
      ∀ i : Fin 3,
        μ * (∑ j, kelvinPartial (kelvinPartial (fun y => u y i) j) j x) +
        (lam + μ) * (∑ j, kelvinPartial (kelvinPartial (fun y => u y j) j) i x) = 0) ∧
    (∀ x : Fin 3 → ℝ, eshelbyConfocalLevel a x 0 = 1 →
      ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ x ∈ U ∧
        ∃ um up : (Fin 3 → ℝ) → (Fin 3 → ℝ),
          ContDiffOn ℝ 2 um U ∧ ContDiffOn ℝ 2 up U ∧
          (∀ y ∈ U, eshelbyConfocalLevel a y 0 < 1 → um y = u y) ∧
          (∀ y ∈ U, 1 < eshelbyConfocalLevel a y 0 → up y = u y) ∧
          ∀ i : Fin 3,
            (∑ j, eshelbyEllipsoidConormal a x j *
              (eshelbyLameStressOfBranch lam μ um x i j - eshelbyIsotropicEigenstress lam μ E i j)) =
            ∑ j, eshelbyEllipsoidConormal a x j * eshelbyLameStressOfBranch lam μ up x i j) := by
  sorry

end Coelestis.Elasticity
