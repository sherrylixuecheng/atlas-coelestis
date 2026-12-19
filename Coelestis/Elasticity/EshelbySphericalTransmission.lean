import Coelestis.Elasticity.EshelbySphericalShearModes
import Coelestis.Elasticity.EshelbyShearCartesianGradient
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# EA-14 · Cartesian interface matching for the trace-free spherical inclusion

Use the interior affine displacement and the exterior pair of inverse
radial multipoles for a symmetric trace-free eigenstrain. At each point
of the unit sphere, take Cartesian derivatives of the exterior field and
contract its isotropic stress with the outward normal. This gives the same
traction as the interior stress after subtracting the eigenstrain. The
result checks the actual fields for the explicit Lamé-dependent
coefficients. Weak transmission, full equilibrium of the patched field,
and nonspherical inclusions remain separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.Elasticity

/-- First and second radial multipoles expressed in squared-radius coordinates. -/
noncomputable def eshelbyShearSquaredProfile (a b p q s : ℝ) : ℝ :=
  a * s ^ (-p / 2) + b * s ^ (-q / 2)

private theorem eshelby_shear_squared_profile_deriv (a b p q : ℝ) :
    HasDerivAt (eshelbyShearSquaredProfile a b p q)
      ((-p * a - q * b) / 2) 1 := by
  have hp := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -p / 2)
    (Or.inl one_ne_zero)
  have hq := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -q / 2)
    (Or.inl one_ne_zero)
  apply ((hp.const_mul a).add (hq.const_mul b)).congr_deriv
  simp only [Real.one_rpow]
  ring

/-- The explicit shear multipoles match both displacement and physical traction
at every point of the unit sphere. The right-hand traction is the stress
of the interior affine field with the prescribed eigenstrain subtracted. -/
theorem eshelby_spherical_shear_cartesian_transmission
    (lam μ : ℝ) (hμ : 0 < μ) (hbulk : 0 < 3 * lam + 2 * μ)
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i)
    (hTrace : ∑ j, E j j = 0)
    (x : Fin 3 → ℝ) (hRadius : eshelbyShearRadiusSq x = 1) (i : Fin 3) :
    let A := 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ))
    let a := 2 * μ / (3 * (lam + 2 * μ))
    let b := (lam + μ) / (lam + 2 * μ)
    let F := eshelbyShearSquaredProfile a (2 * b / 5) 3 5
    let G := eshelbyShearSquaredProfile b (-b) 5 7
    let D := fun j k => deriv (fun t =>
      eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x k t) j) 0
    eshelbyShearDisplacement E F G x i = A * eshelbyShearLinear E x i ∧
      μ * (∑ j, (D i j + D j i) * x j) + lam * (∑ j, D j j) * x i =
        2 * μ * (A - 1) * eshelbyShearLinear E x i := by
  dsimp only
  let A := 2 * (3 * lam + 8 * μ) / (15 * (lam + 2 * μ))
  let a := 2 * μ / (3 * (lam + 2 * μ))
  let b := (lam + μ) / (lam + 2 * μ)
  let c := 2 * b / 5
  let d := -b
  let F := eshelbyShearSquaredProfile a c 3 5
  let G := eshelbyShearSquaredProfile b d 5 7
  let f' := -3 * a - 5 * c
  let g' := -5 * b - 7 * d
  have hmatch : EshelbyShearMatching lam μ A a b c d :=
    (eshelby_spherical_shear_matching_iff lam μ A a b c d hμ hbulk).mpr
      ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold EshelbyShearMatching at hmatch
  obtain ⟨_, _, hF1, hG1, hT, hN⟩ := hmatch
  have hF : F 1 = A := by simpa [F, eshelbyShearSquaredProfile] using hF1
  have hG : G 1 = 0 := by simpa [G, eshelbyShearSquaredProfile] using hG1
  have hDF : HasDerivAt F (f' / 2) 1 := by
    exact eshelby_shear_squared_profile_deriv a c 3 5
  have hDG : HasDerivAt G (g' / 2) 1 := by
    exact eshelby_shear_squared_profile_deriv b d 5 7
  change eshelbyShearDisplacement E F G x i = A * eshelbyShearLinear E x i ∧ _
  constructor
  · simp [eshelbyShearDisplacement, hRadius, hF, hG]
  · rw [eshelby_shear_cartesian_traction E hSym hTrace F G x (f' / 2) (g' / 2)
        lam μ hRadius hDF hDG hG i, hF]
    have hT' : μ * (2 * A + 2 * (f' / 2)) = 2 * μ * (A - 1) := by
      linear_combination hT
    have hN' : 2 * (lam + μ) * (f' / 2) + 2 * (lam + 2 * μ) * (g' / 2) = 0 := by
      linear_combination hN
    rw [hT', hN']
    ring

end Coelestis.Elasticity
