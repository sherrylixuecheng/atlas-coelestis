import Coelestis.Elasticity.EshelbyShearCartesianGradient
import Mathlib

/-!
# EA-14 · Exterior divergence and its gradient for the spherical shear ansatz

Take the Cartesian shear displacement F(s) E x + G(s)(xᵀ E x)x
with s=xᵀx and trace-free symmetric eigenstrain E. Coordinate derivatives
give div u = H(s)(xᵀ E x), where H=2F′+2sG′+5G. Differentiating that
expression recovers the gradient-of-divergence term of the exterior
Navier operator. The Laplacian, weak transmission, arbitrary-field
uniqueness, and nonspherical ellipsoids remain separate.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open scoped BigOperators

/-- Scalar factor in the spherical shear divergence. -/
noncomputable def eshelbyShearDivergenceFactor (F G : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * deriv F s + 2 * s * deriv G s + 5 * G s

/-- Derivative of the quadratic form `xᵀ E x` along the `j`th coordinate path for symmetric `E`. -/
theorem hasDerivAt_eshelbyQuadratic (E : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, E i j = E j i) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearQuadratic E (eshelbyShearCoordinateLine x j t))
      (2 * eshelbyShearLinear E x j) 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasDerivAt_eshelbyCoordinateLine x j i).mul (hasDerivAt_eshelbyLinear E x i j))
  apply h.congr_deriv
  simp only [eshelbyCoordinateLine_zero, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have he : (∑ i, x i * E i j) = eshelbyShearLinear E x j := by
    unfold eshelbyShearLinear
    apply Finset.sum_congr rfl
    intro i _
    rw [hSym i j, mul_comm]
  rw [he, two_mul]

set_option maxHeartbeats 2000000 in
/-- The Cartesian divergence of the general exterior shear displacement. -/
theorem eshelby_exterior_shear_divergence (E : Fin 3 → Fin 3 → ℝ)
    (hSym : ∀ i j, E i j = E j i) (hTr : ∑ i, E i i = 0)
    (F G : ℝ → ℝ) (x : Fin 3 → ℝ)
    (hF : DifferentiableAt ℝ F (eshelbyShearRadiusSq x))
    (hG : DifferentiableAt ℝ G (eshelbyShearRadiusSq x)) :
    (∑ i, deriv (fun t => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine x i t) i) 0) =
      eshelbyShearDivergenceFactor F G (eshelbyShearRadiusSq x) * eshelbyShearQuadratic E x := by
  let s := eshelbyShearRadiusSq x
  let q := eshelbyShearQuadratic E x
  let Y := eshelbyShearLinear E x
  have hj (j : Fin 3) : HasDerivAt (fun t => eshelbyShearDisplacement E F G
      (eshelbyShearCoordinateLine x j t) j)
      (F s * E j j + 2 * deriv F s * (x j * Y j) + (2 * deriv G s * q) * x j ^ 2 +
        2 * G s * (x j * Y j) + G s * q) 0 := by
    have hs := hasDerivAt_eshelbyRadiusSq x j
    have hs0 : eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j 0) = s := by
      simp [s, eshelbyCoordinateLine_zero]
    have hFd : HasDerivAt F (deriv F s) (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j 0)) := by
      rw [hs0]
      exact hF.hasDerivAt
    have hGd : HasDerivAt G (deriv G s) (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j 0)) := by
      rw [hs0]
      exact hG.hasDerivAt
    have h := ((hFd.comp 0 hs).mul (hasDerivAt_eshelbyLinear E x j j)).add
      ((hGd.comp 0 hs).mul
        ((hasDerivAt_eshelbyQuadratic E hSym x j).mul (hasDerivAt_eshelbyCoordinateLine x j j)))
    apply h.congr_deriv
    simp only [Function.comp_def, Pi.mul_apply, eshelbyCoordinateLine_zero, ite_true,
      s, q, Y]
    ring
  simp_rw [(hj _).deriv, Finset.sum_add_distrib, ← Finset.mul_sum, hTr, mul_zero, zero_add]
  rw [show (∑ i, x i * Y i) = q by rfl, show (∑ i, x i ^ 2) = s by rfl]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, eshelbyShearDivergenceFactor]
  change _ = (2 * deriv F s + 2 * s * deriv G s + 5 * G s) * q
  ring

set_option maxHeartbeats 2000000 in
/-- The gradient of the divergence factor times the trace-free quadratic form. -/
theorem eshelby_exterior_shear_gradient_divergence
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i) (hTr : ∑ i, E i i = 0)
    (F G : ℝ → ℝ) (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x : Fin 3 → ℝ) (j : Fin 3) (h' : ℝ)
    (hH : HasDerivAt (eshelbyShearDivergenceFactor F G) h' (eshelbyShearRadiusSq x)) :
    HasDerivAt (fun t =>
      ∑ i, deriv (fun z => eshelbyShearDisplacement E F G
        (eshelbyShearCoordinateLine (eshelbyShearCoordinateLine x j t) i z) i) 0)
      (2 * eshelbyShearDivergenceFactor F G (eshelbyShearRadiusSq x) * eshelbyShearLinear E x j +
        2 * x j * h' * eshelbyShearQuadratic E x) 0 := by
  have hs := hasDerivAt_eshelbyRadiusSq x j
  have hs0 : eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j 0) = eshelbyShearRadiusSq x := by
    simp [eshelbyCoordinateLine_zero]
  have hH' := hH
  rw [← hs0] at hH'
  have h : HasDerivAt
      (fun t => eshelbyShearDivergenceFactor F G
        (eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t)) *
          eshelbyShearQuadratic E (eshelbyShearCoordinateLine x j t))
      (2 * eshelbyShearDivergenceFactor F G (eshelbyShearRadiusSq x) * eshelbyShearLinear E x j +
        2 * x j * h' * eshelbyShearQuadratic E x) 0 := by
    apply ((hH'.comp 0 hs).mul (hasDerivAt_eshelbyQuadratic E hSym x j)).congr_deriv
    simp only [Function.comp_def, hs0, eshelbyCoordinateLine_zero]
    ring
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => eshelby_exterior_shear_divergence E hSym hTr F G
    (eshelbyShearCoordinateLine x j t) (hF _) (hG _)

end Coelestis.Elasticity
