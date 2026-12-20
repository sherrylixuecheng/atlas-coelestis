import Coelestis.Elasticity.EshelbySphericalShearEquilibrium
set_option autoImplicit false
namespace Coelestis.Elasticity
/-- Human reference: Eshelby's spherical inclusion calculation is in
Eshelby, Proc. Roy. Soc. A 241 (1957), 376--396,
https://doi.org/10.1098/rspa.1957.0140.  This is the explicitly proved unit
sphere, trace-free shear version; the general ellipsoidal theorem is excluded. -/
theorem eshelby_spherical_parent_assembly
    (lam μ : ℝ) (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ)
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i)
    (hTrace : ∑ j, E j j = 0) :
    let A := 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ))
    let a := 2 * μ / (3 * (lam + 2 * μ))
    let b := (lam + μ) / (lam + 2 * μ)
    let F := eshelbyExteriorShearProfile a (2 * b / 5) 3 5
    let G := eshelbyExteriorShearProfile b (-b) 5 7
    let uIn := fun x i => A * eshelbyShearLinear E x i
    let uOut := eshelbyShearDisplacement E F G
    (∀ x i, eshelbyCartesianNavier lam μ uIn x i = 0) ∧
    (∀ x, 1 < eshelbyShearRadiusSq x → ∀ i, eshelbyCartesianNavier lam μ uOut x i = 0) ∧
    (∀ x, eshelbyShearRadiusSq x = 1 → ∀ i,
      let D := fun j k => deriv (fun t => uOut (eshelbyShearCoordinateLine x k t) j) 0
      uOut x i = uIn x i ∧
      μ * (∑ j, (D i j + D j i) * x j) + lam * (∑ j, D j j) * x i =
        2 * μ * (A - 1) * eshelbyShearLinear E x i) := by
  exact eshelby_spherical_shear_strong_transmission lam μ hμ hbulk E hSym hTrace
end Coelestis.Elasticity
