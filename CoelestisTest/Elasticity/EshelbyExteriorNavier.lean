import Coelestis.Elasticity.EshelbyExteriorNavier

/-! # EA-14 · Navier reduction for a concrete trace-free shear

Witness (W): the symmetric trace-free eigenstrain `E = diag(1, -1, 0)`, the non-constant
radial profiles `F s = 245 s`, `G s = 17 s`, the off-axis point `x = (1, 2, 0)` (so
`s = |x|² = 5`), and Lamé constants `μ = 7`, `λ = -16`. At `s = 5` the two scalar radial
equations hold (`7·2790 - 18·1085 = 0` and `7·306 - 18·119 = 0`), so
`eshelby_exterior_shear_navier` applies. The theorem is pointwise in `s`; these polynomial
profiles are chosen to satisfy the radial equations at one point and are not the decaying
exterior Eshelby solution, and `λ < 0` is allowed because the statement assumes no
ellipticity.

Known answers (K): `|x|² = 5`, `(E x) = (1, -2, 0)`, `x·E x = -3`, and the Cartesian
Laplacian of the first displacement component equals `2790·1 + 306·(-3)·1 = 1872`.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

private def shearE : Fin 3 → Fin 3 → ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
private def shearX : Fin 3 → ℝ := ![1, 2, 0]

private theorem shearE_symm : ∀ i j, shearE i j = shearE j i := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [shearE]

private theorem shearE_trace : ∑ j, shearE j j = 0 := by
  simp [shearE, Fin.sum_univ_three]

private theorem shear_radius : eshelbyShearRadiusSq shearX = 5 := by
  norm_num [eshelbyShearRadiusSq, shearX, Fin.sum_univ_three]

private theorem shear_linear :
    eshelbyShearLinear shearE shearX 0 = 1 ∧ eshelbyShearLinear shearE shearX 1 = -2 ∧
      eshelbyShearLinear shearE shearX 2 = 0 := by
  norm_num [eshelbyShearLinear, shearE, shearX, Fin.sum_univ_three]

private theorem shear_quadratic : eshelbyShearQuadratic shearE shearX = -3 := by
  norm_num [eshelbyShearQuadratic, eshelbyShearLinear, shearE, shearX, Fin.sum_univ_three]

-- Known answers: radius, linear and quadratic parts at `x = (1, 2, 0)`.
example : eshelbyShearRadiusSq shearX = 5 ∧ eshelbyShearLinear shearE shearX 1 = -2 ∧
    eshelbyShearQuadratic shearE shearX = -3 :=
  ⟨shear_radius, shear_linear.2.1, shear_quadratic⟩

private theorem derivF : deriv (fun s : ℝ => 245 * s) = fun _ => 245 := by
  funext s; simp

private theorem derivG : deriv (fun s : ℝ => 17 * s) = fun _ => 17 := by
  funext s; simp

private theorem divFactor :
    eshelbyShearDivergenceFactor (fun s : ℝ => 245 * s) (fun s => 17 * s) =
      fun s => 490 + 119 * s := by
  funext s; simp only [eshelbyShearDivergenceFactor, derivF, derivG]; ring

-- Known answer: the Cartesian Laplacian of the first component is `1872`.
example : (∑ j, deriv (fun t => deriv (fun z => eshelbyShearDisplacement shearE
      (fun s => 245 * s) (fun s => 17 * s)
      (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine shearX j t) j z) 0) 0) 0) =
      1872 := by
  rw [eshelby_exterior_shear_laplacian shearE (fun s => 245 * s) (fun s => 17 * s) shearX 0
    shearE_symm shearE_trace (by fun_prop) (by fun_prop)
    (by rw [derivF]; exact differentiableAt_const _)
    (by rw [derivG]; exact differentiableAt_const _)]
  simp only [derivF, derivG, deriv_const', shear_radius, shear_linear.1, shear_quadratic]
  norm_num [shearX]

-- Witness: the Navier operator vanishes for this non-constant shear field.
example (i : Fin 3) :
    7 * (∑ j, deriv (fun t => deriv (fun z => eshelbyShearDisplacement shearE
      (fun s => 245 * s) (fun s => 17 * s)
      (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine shearX j t) j z) i) 0) 0) +
      (-16 + 7) * deriv (fun t => ∑ j, deriv (fun z => eshelbyShearDisplacement shearE
        (fun s => 245 * s) (fun s => 17 * s)
        (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine shearX i t) j z) j) 0) 0 = 0 :=
  eshelby_exterior_shear_navier shearE (fun s => 245 * s) (fun s => 17 * s) shearX i (-16) 7 119
    shearE_symm shearE_trace (by fun_prop) (by fun_prop)
    (by rw [derivF]; exact differentiableAt_const _)
    (by rw [derivG]; exact differentiableAt_const _)
    (by
      rw [divFactor]
      simpa using ((hasDerivAt_id (eshelbyShearRadiusSq shearX)).const_mul (119 : ℝ)).const_add
        (490 : ℝ))
    (by
      simp only [divFactor, derivF, derivG, deriv_const', shear_radius]
      norm_num)
    (by
      simp only [derivG, deriv_const', shear_radius]
      norm_num)

end Coelestis.Elasticity
