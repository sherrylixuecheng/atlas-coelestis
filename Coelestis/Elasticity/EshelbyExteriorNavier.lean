import Coelestis.Elasticity.EshelbyExteriorDivergence

/-!
# EA-14 · The Cartesian Navier operator on the spherical shear ansatz

For a symmetric trace-free eigenstrain, differentiate the radial shear
ansatz along Cartesian coordinate lines. The vector Laplacian and gradient
of divergence reduce to two scalar coefficients. The calculation gives the exterior differential reduction for smooth
radial profiles. Substitution of the inverse-power profiles, global
weak transmission and general ellipsoids are separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

private theorem exterior_coord (x : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearCoordinateLine x j t i) (if i = j then 1 else 0) 0 := by
  by_cases h : i = j
  · simpa [eshelbyShearCoordinateLine, h] using ((hasDerivAt_id' (0 : ℝ)).const_add (x i))
  · simpa [eshelbyShearCoordinateLine, h] using hasDerivAt_const (0 : ℝ) (x i)

private theorem exterior_zero (x : Fin 3 → ℝ) (j : Fin 3) :
    eshelbyShearCoordinateLine x j 0 = x := by
  funext i
  simp [eshelbyShearCoordinateLine]

private theorem exterior_rad (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t)) (2 * x j) 0 := by
  unfold eshelbyShearRadiusSq
  have h := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (exterior_coord x i j).pow 2)
  simpa [exterior_zero, mul_ite, Finset.sum_ite_eq'] using h

private theorem exterior_linear (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearLinear E (eshelbyShearCoordinateLine x j t) i) (E i j) 0 := by
  unfold eshelbyShearLinear
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (exterior_coord x k j).const_mul (E i k))
  simpa [mul_ite, Finset.sum_ite_eq'] using h

private theorem exterior_quad (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (j : Fin 3)
    (hSym : ∀ i k, E i k = E k i) :
    HasDerivAt (fun t => eshelbyShearQuadratic E (eshelbyShearCoordinateLine x j t))
      (2 * eshelbyShearLinear E x j) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (exterior_coord x i j).mul (exterior_linear E x i j))
  apply h.congr_deriv
  simp only [exterior_zero, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  have hsum : (∑ i, x i * E i j) = eshelbyShearLinear E x j :=
    Finset.sum_congr rfl (fun i _ => by rw [hSym i j, mul_comm])
  rw [hsum, two_mul, if_pos (Finset.mem_univ j)]

private noncomputable def firstShear (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  let s := eshelbyShearRadiusSq x
  let Y := eshelbyShearLinear E x
  let q := eshelbyShearQuadratic E x
  2 * x j * deriv F s * Y i + F s * E i j +
    2 * x j * deriv G s * q * x i +
    G s * (2 * Y j * x i + q * (if i = j then 1 else 0))

private theorem firstShear_deriv (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) (hSym : ∀ i k, E i k = E k i)
    (hF : DifferentiableAt ℝ F (eshelbyShearRadiusSq x))
    (hG : DifferentiableAt ℝ G (eshelbyShearRadiusSq x)) :
    HasDerivAt (fun t => eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x j t) i)
      (firstShear E F G x i j) 0 := by
  have hs := exterior_rad x j
  have hz := (congrArg eshelbyShearRadiusSq (exterior_zero x j)).symm
  have hF' := HasDerivAt.comp_of_eq 0 hF.hasDerivAt hs hz
  have hG' := HasDerivAt.comp_of_eq 0 hG.hasDerivAt hs hz
  apply ((hF'.mul (exterior_linear E x i j)).add
    (hG'.mul ((exterior_quad E x j hSym).mul (exterior_coord x i j)))).congr_deriv
  simp only [Function.comp_apply, Pi.mul_apply, exterior_zero, firstShear]
  ring

private theorem secondShear_deriv (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ)
    (x : Fin 3 → ℝ) (i j : Fin 3) (hSym : ∀ i k, E i k = E k i)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFF : DifferentiableAt ℝ (deriv F) (eshelbyShearRadiusSq x))
    (hGG : DifferentiableAt ℝ (deriv G) (eshelbyShearRadiusSq x)) :
    let s := eshelbyShearRadiusSq x
    let Y := eshelbyShearLinear E x
    let q := eshelbyShearQuadratic E x
    let d : ℝ := if i = j then 1 else 0
    deriv (fun t => deriv (fun z => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0 =
      (2 * deriv F s + 4 * x j ^ 2 * deriv (deriv F) s) * Y i +
        4 * x j * deriv F s * E i j +
        (2 * deriv G s + 4 * x j ^ 2 * deriv (deriv G) s) * q * x i +
        4 * x j * deriv G s * (2 * Y j * x i + q * d) +
        G s * (2 * E j j * x i + 4 * d * Y j) := by
  let path := eshelbyShearCoordinateLine x j
  let sf := fun t => eshelbyShearRadiusSq (path t)
  have hz : eshelbyShearRadiusSq x = sf 0 := by simp [sf, path, exterior_zero]
  have hs : HasDerivAt sf (2 * x j) 0 := exterior_rad x j
  have hF' := HasDerivAt.comp_of_eq 0 (hF _).hasDerivAt hs hz
  have hG' := HasDerivAt.comp_of_eq 0 (hG _).hasDerivAt hs hz
  have hFF' := HasDerivAt.comp_of_eq 0 hFF.hasDerivAt hs hz
  have hGG' := HasDerivAt.comp_of_eq 0 hGG.hasDerivAt hs hz
  have hX := exterior_coord x i j
  have hXj := (exterior_coord x j j).const_mul 2
  have hY := exterior_linear E x i j
  have hYj := (exterior_linear E x j j).const_mul 2
  have hQ := exterior_quad E x j hSym
  have hTerm1 := ((hXj.mul hFF').mul hY).add (hF'.mul_const (E i j))
  have hTerm2 := (((hXj.mul hGG').mul hQ).mul hX)
  have hTerm3 := hG'.mul ((hYj.mul hX).add (hQ.mul_const (if i = j then 1 else 0)))
  have h := (hTerm1.add hTerm2).add hTerm3
  change deriv (fun t => deriv (fun z => eshelbyShearDisplacement E F G
    (eshelbyShearCoordinateLine (path t) j z) i) 0) 0 = _
  rw [show (fun t => deriv (fun z => eshelbyShearDisplacement E F G
    (eshelbyShearCoordinateLine (path t) j z) i) 0) =
      (fun t => firstShear E F G (path t) i j) by
    funext t
    exact (firstShear_deriv E F G (path t) i j hSym (hF _) (hG _)).deriv]
  apply HasDerivAt.deriv
  apply h.congr_deriv
  simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, sf, path, exterior_zero,
    eq_self, ite_true]
  ring <;> simp only [ite_true] <;> ring

/-- Actual Cartesian Laplacian of the exterior spherical shear field. -/
theorem eshelby_exterior_shear_laplacian
    (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (hSym : ∀ i j, E i j = E j i) (hTr : ∑ j, E j j = 0)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFF : DifferentiableAt ℝ (deriv F) (eshelbyShearRadiusSq x))
    (hGG : DifferentiableAt ℝ (deriv G) (eshelbyShearRadiusSq x)) :
    let s := eshelbyShearRadiusSq x
    (∑ j, deriv (fun t => deriv (fun z => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0) =
      (4 * s * deriv (deriv F) s + 10 * deriv F s + 4 * G s) * eshelbyShearLinear E x i +
        (4 * s * deriv (deriv G) s + 18 * deriv G s) * eshelbyShearQuadratic E x * x i := by
  dsimp only
  simp_rw [secondShear_deriv E F G x i _ hSym hF hG hFF hGG]
  simp only [Fin.sum_univ_three] at hTr
  fin_cases i <;>
    norm_num [Fin.sum_univ_three, eshelbyShearLinear, eshelbyShearQuadratic, eshelbyShearRadiusSq]
  · linear_combination 2 * G (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * x 0 * hTr
  · linear_combination 2 * G (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * x 1 * hTr
  · linear_combination 2 * G (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * x 2 * hTr

/-- If the two scalar radial equations hold, the actual exterior Navier
operator vanishes. -/
theorem eshelby_exterior_shear_navier
    (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (lam μ h' : ℝ) (hSym : ∀ i j, E i j = E j i) (hTr : ∑ j, E j j = 0)
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hFF : DifferentiableAt ℝ (deriv F) (eshelbyShearRadiusSq x))
    (hGG : DifferentiableAt ℝ (deriv G) (eshelbyShearRadiusSq x))
    (hH : HasDerivAt (eshelbyShearDivergenceFactor F G) h' (eshelbyShearRadiusSq x))
    (hLinear : let s := eshelbyShearRadiusSq x
      μ * (4 * s * deriv (deriv F) s + 10 * deriv F s + 4 * G s) +
        2 * (lam + μ) * eshelbyShearDivergenceFactor F G s = 0)
    (hQuad : let s := eshelbyShearRadiusSq x
      μ * (4 * s * deriv (deriv G) s + 18 * deriv G s) + 2 * (lam + μ) * h' = 0) :
    μ * (∑ j, deriv (fun t => deriv (fun z => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) j z) i) 0) 0) +
      (lam + μ) * deriv (fun t => ∑ j, deriv (fun z => eshelbyShearDisplacement E F G
        (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x i t) j z) j) 0) 0 = 0 := by
  rw [eshelby_exterior_shear_laplacian E F G x i hSym hTr hF hG hFF hGG,
    (eshelby_exterior_shear_gradient_divergence E hSym hTr F G hF hG x i h' hH).deriv]
  dsimp only at hLinear hQuad
  linear_combination eshelbyShearLinear E x i * hLinear +
    (eshelbyShearQuadratic E x * x i) * hQuad

end Coelestis.Elasticity
