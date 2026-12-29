import CoelestisStatements.Elasticity.EshelbyKelvinVolumeKernel
import CoelestisStatements.Elasticity.EshelbyEllipsoidBiPotentialQuartic

/-!
# EA-14 · Uniform interior strain of the Kelvin scalar-potential field

For positive semiaxes the scalar-potential representation uses the actual
Newtonian and radius volume potentials of the ellipsoid. For a constant
eigenstrain, the symmetrized coordinate derivative of this displacement
is constant throughout the open interior.
-/

set_option autoImplicit false

open LiebThirring WithLp

namespace Coelestis.Elasticity

/-- The scalar-potential form of the Kelvin displacement, using the actual ellipsoid volume potentials. -/
noncomputable def eshelbyEllipsoidKelvinPotentialDisplacement (a : Fin 3 → ℝ) (lam μ : ℝ)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let Φ := fun y : Fin 3 → ℝ => eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 y)
  let Ψ := fun y : Fin 3 → ℝ => eshelbyEllipsoidBiPotential a (toLp 2 y)
  let K := fun j : Fin 3 => fun y : Fin 3 → ℝ =>
    μ⁻¹ * ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * Φ y +
      ((lam + μ) / (μ * (lam + 2 * μ))) * kelvinPartial (kelvinPartial Ψ i) j y
  let W := fun j k : Fin 3 => eshelbyIsotropicEigenstress lam μ E j k
  0 - ∑ j : Fin 3, ∑ k : Fin 3, W j k * kelvinPartial (K j) k x

/-- The strain of the scalar-potential Kelvin field is one constant symmetric tensor throughout the open ellipsoid. -/
theorem eshelby_ellipsoid_kelvin_potential_uniform_strain (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ : ℝ) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ S : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) ∧
      ∀ (x : Fin 3 → ℝ), eshelbyConfocalLevel a x 0 < 1 → ∀ i j,
        (kelvinPartial (fun y => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E y i) j x +
          kelvinPartial (fun y => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E y j) i x) / 2 =
          S i j := by
  sorry

end Coelestis.Elasticity
