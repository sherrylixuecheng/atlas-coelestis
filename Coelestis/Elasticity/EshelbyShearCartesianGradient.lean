import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Cartesian shear gradient at a spherical Eshelby interface (EA-14 supplement)

The shear ansatz is `F(s) E x + G(s) (xᵀ E x) x`, with `s=xᵀx`.
We compute its coordinate derivatives directly. At the unit sphere,
displacement matching has `G(1)=0`. Contracting the symmetric gradient
and its trace with the outward normal then gives the two traction
coefficients used in the reduced spherical matching equations. Derivatives
with respect to `s` convert to radial derivatives by a factor of two
at the interface. Exterior equilibrium, weak transmission and the
nonspherical ellipsoid remain open.
-/

open scoped BigOperators

namespace Coelestis.Elasticity

set_option autoImplicit false


/-- Coordinate norm squared for the radial shear ansatz. -/
def eshelbyShearRadiusSq (x : Fin 3 → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Linear part of the shear ansatz. -/
def eshelbyShearLinear (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j, E i j * x j

/-- Quadratic part of the shear ansatz. -/
def eshelbyShearQuadratic (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, x i * eshelbyShearLinear E x i

/-- The coordinate path in the `j`th direction. -/
def eshelbyShearCoordinateLine (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) (i : Fin 3) : ℝ :=
  x i + (if i = j then t else 0)

/-- Exterior spherical shear displacement in squared-radius coordinates. -/
def eshelbyShearDisplacement (E : Fin 3 → Fin 3 → ℝ) (F G : ℝ → ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  F (eshelbyShearRadiusSq x) * eshelbyShearLinear E x i +
    G (eshelbyShearRadiusSq x) * (eshelbyShearQuadratic E x * x i)

/-- The coordinate path starts at `x`. -/
theorem eshelbyCoordinateLine_zero (x : Fin 3 → ℝ) (j : Fin 3) :
    eshelbyShearCoordinateLine x j 0 = x := by
  funext k
  simp [eshelbyShearCoordinateLine]

/-- Derivative of the `k`th coordinate along the `j`th coordinate path. -/
theorem hasDerivAt_eshelbyCoordinateLine (x : Fin 3 → ℝ) (j k : Fin 3) :
    HasDerivAt (fun t => eshelbyShearCoordinateLine x j t k) (if k = j then 1 else 0) 0 := by
  by_cases hk : k = j
  · simpa only [eshelbyShearCoordinateLine, hk, ite_true] using
      (hasDerivAt_id' (0 : ℝ)).const_add (x k)
  · simpa only [eshelbyShearCoordinateLine, hk, ite_false, add_zero] using
      hasDerivAt_const (0 : ℝ) (x k)

/-- Derivative of `|x + t e_j|²` at `t = 0` is `2 x_j`. -/
theorem hasDerivAt_eshelbyRadiusSq (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearRadiusSq (eshelbyShearCoordinateLine x j t))
      (2 * x j) 0 := by
  have hTerm (k : Fin 3) :
      HasDerivAt (fun t => eshelbyShearCoordinateLine x j t k ^ 2)
        (2 * x k * (if k = j then 1 else 0)) 0 := by
    have hZero := congrFun (eshelbyCoordinateLine_zero x j) k
    simpa [hZero] using (hasDerivAt_eshelbyCoordinateLine x j k).fun_pow 2
  have hSum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k t => eshelbyShearCoordinateLine x j t k ^ 2) (fun k _ => hTerm k)
  have hValue : (∑ k : Fin 3, 2 * x k * (if k = j then 1 else 0)) = 2 * x j := by
    simp [mul_ite, Finset.sum_ite_eq']
  exact hSum.congr_deriv hValue

/-- Derivative of the linear field `E x` along the `j`th coordinate path. -/
theorem hasDerivAt_eshelbyLinear (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (i j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearLinear E (eshelbyShearCoordinateLine x j t) i) (E i j) 0 := by
  have hSum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun k t => E i k * eshelbyShearCoordinateLine x j t k)
    (fun k _ => (hasDerivAt_eshelbyCoordinateLine x j k).const_mul (E i k))
  have hValue : (∑ k : Fin 3, E i k * (if k = j then 1 else 0)) = E i j := by
    simp [mul_ite, Finset.sum_ite_eq']
  exact hSum.congr_deriv hValue

private theorem differentiableAt_eshelbyQuadratic (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (j : Fin 3) :
    DifferentiableAt ℝ (fun t => eshelbyShearQuadratic E (eshelbyShearCoordinateLine x j t)) 0 := by
  unfold eshelbyShearQuadratic
  exact DifferentiableAt.fun_sum (u := Finset.univ) fun k _ =>
    (hasDerivAt_eshelbyCoordinateLine x j k).differentiableAt.fun_mul
      (hasDerivAt_eshelbyLinear E x k j).differentiableAt

private theorem hasDerivAt_matchedShearPath
    (F G S Y Q X : ℝ → ℝ) (dF dG dS dY : ℝ)
    (hRadius : S 0 = 1) (hF : HasDerivAt F dF 1) (hG : HasDerivAt G dG 1)
    (hMatch : G 1 = 0) (hS : HasDerivAt S dS 0) (hY : HasDerivAt Y dY 0)
    (hQ : DifferentiableAt ℝ Q 0) (hX : DifferentiableAt ℝ X 0) :
    HasDerivAt (fun t => F (S t) * Y t + G (S t) * (Q t * X t))
      (F 1 * dY + dF * dS * Y 0 + dG * dS * (Q 0 * X 0)) 0 := by
  have hFAt : HasDerivAt F dF (S 0) := by rwa [hRadius]
  have hGAt : HasDerivAt G dG (S 0) := by rwa [hRadius]
  have hFirst := (hFAt.comp 0 hS).fun_mul hY
  have hSecond := (hGAt.comp 0 hS).fun_mul (hQ.hasDerivAt.fun_mul hX.hasDerivAt)
  refine (hFirst.fun_add hSecond).congr_deriv ?_
  simp only [Function.comp_apply, hRadius, hMatch, zero_mul, add_zero]
  ring

/-- The Cartesian gradient on the matched unit sphere, before applying the
isotropic traction law. -/
theorem eshelby_shear_cartesian_gradient
    (E : Fin 3 → Fin 3 → ℝ)
    (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (dF dG : ℝ)
    (hRadius : eshelbyShearRadiusSq x = 1)
    (hF : HasDerivAt F dF 1) (hG : HasDerivAt G dG 1) (hMatch : G 1 = 0)
    (i j : Fin 3) :
    HasDerivAt (fun t => eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x j t) i)
      (F 1 * E i j + dF * (2 * x j) * eshelbyShearLinear E x i +
        dG * (2 * x j) * (eshelbyShearQuadratic E x * x i)) 0 := by
  let path := eshelbyShearCoordinateLine x j
  have hZero : path 0 = x := eshelbyCoordinateLine_zero x j
  have hRadiusAt : eshelbyShearRadiusSq (path 0) = 1 := by rwa [hZero]
  have h := hasDerivAt_matchedShearPath F G
    (fun t => eshelbyShearRadiusSq (path t)) (fun t => eshelbyShearLinear E (path t) i)
    (fun t => eshelbyShearQuadratic E (path t)) (fun t => path t i)
    dF dG (2 * x j) (E i j) hRadiusAt hF hG hMatch
    (hasDerivAt_eshelbyRadiusSq x j) (hasDerivAt_eshelbyLinear E x i j)
    (differentiableAt_eshelbyQuadratic E x j) (hasDerivAt_eshelbyCoordinateLine x j i).differentiableAt
  change HasDerivAt (fun t => eshelbyShearDisplacement E F G (path t) i) _ 0
  simpa only [hZero, eshelbyShearDisplacement] using h

/-- Contracting the actual Cartesian gradient with the unit radial normal
gives the two reduced traction components used in spherical shear matching. -/
theorem eshelby_shear_cartesian_traction
    (E : Fin 3 → Fin 3 → ℝ) (hSym : ∀ i j, E i j = E j i)
    (hTrace : ∑ j, E j j = 0)
    (F G : ℝ → ℝ) (x : Fin 3 → ℝ) (dF dG lam μ : ℝ)
    (hRadius : eshelbyShearRadiusSq x = 1)
    (hF : HasDerivAt F dF 1) (hG : HasDerivAt G dG 1) (hMatch : G 1 = 0)
    (i : Fin 3) :
    let D := fun i j => deriv (fun t =>
      eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x j t) i) 0
    μ * (∑ j, (D i j + D j i) * x j) + lam * (∑ j, D j j) * x i =
      μ * (2 * F 1 + 2 * dF) * eshelbyShearLinear E x i +
        (2 * (lam + μ) * dF + 2 * (lam + 2 * μ) * dG) *
          eshelbyShearQuadratic E x * x i := by
  let D := fun i j => deriv (fun t =>
    eshelbyShearDisplacement E F G (eshelbyShearCoordinateLine x j t) i) 0
  let Y := eshelbyShearLinear E x
  let Q := eshelbyShearQuadratic E x
  have hD (i j : Fin 3) :
      D i j = F 1 * E i j + dF * (2 * x j) * Y i + dG * (2 * x j) * (Q * x i) :=
    (eshelby_shear_cartesian_gradient E F G x dF dG hRadius hF hG hMatch i j).deriv
  have hNorm : (∑ j, x j ^ 2) = 1 := hRadius
  have hQuad : (∑ j, x j * Y j) = Q := rfl
  have hY (i : Fin 3) : (∑ j, E i j * x j) = Y i := rfl
  change μ * (∑ j, (D i j + D j i) * x j) + lam * (∑ j, D j j) * x i = _
  have hRow : (∑ j, D i j * x j) = (F 1 + 2 * dF) * Y i + 2 * dG * Q * x i := by
    simp_rw [hD, show ∀ j, (F 1 * E i j + dF * (2 * x j) * Y i +
        dG * (2 * x j) * (Q * x i)) * x j =
      F 1 * (E i j * x j) + (2 * dF * Y i) * x j ^ 2 +
        (2 * dG * Q * x i) * x j ^ 2 by intro j; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hY,
      ← Finset.mul_sum, hNorm, ← Finset.mul_sum, hNorm]
    ring
  have hCol : (∑ j, D j i * x j) = F 1 * Y i + 2 * (dF + dG) * Q * x i := by
    simp_rw [hD, hSym _ i, show ∀ j, (F 1 * E i j + dF * (2 * x i) * Y j +
        dG * (2 * x i) * (Q * x j)) * x j =
      F 1 * (E i j * x j) + (2 * dF * x i) * (x j * Y j) +
        (2 * dG * Q * x i) * x j ^ 2 by intro j; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hY,
      ← Finset.mul_sum, hQuad, ← Finset.mul_sum, hNorm]
    ring
  have hDiv : (∑ j, D j j) = (2 * dF + 2 * dG) * Q := by
    simp_rw [hD, show ∀ j, F 1 * E j j + dF * (2 * x j) * Y j +
        dG * (2 * x j) * (Q * x j) =
      F 1 * E j j + (2 * dF) * (x j * Y j) + (2 * dG * Q) * x j ^ 2 by intro j; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hTrace, ← Finset.mul_sum, hQuad, ← Finset.mul_sum, hNorm]
    ring
  conv_lhs => simp only [add_mul]
  rw [Finset.sum_add_distrib, hRow, hCol, hDiv]
  change _ = μ * (2 * F 1 + 2 * dF) * Y i +
    (2 * (lam + μ) * dF + 2 * (lam + 2 * μ) * dG) * Q * x i
  ring
end Coelestis.Elasticity
