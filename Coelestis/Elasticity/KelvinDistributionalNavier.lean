import Coelestis.Elasticity.KelvinOffPoleNavier
import Physlib.SpaceAndTime.Space.Norm.Basic

/-!
# EA-21 · Distributional Navier point source of the Kelvin displacement

The actual Cartesian Kelvin displacement on three-dimensional Euclidean space
defines a tempered distribution. For μ > 0, ν < 1/2 and
(1 − 2ν) λ = 2μν, its Navier operator is −F times the Dirac distribution at
the origin. The coordinates of Physlib's `Space 3` are supplied to the
existing displacement, and all distributional derivatives act on Schwartz tests.

The proof writes the Kelvin tensor using the first and second distributional
derivatives of the radius. Physlib supplies Δr = 2/r and Δ(1/r) = −4πδ₀.
A coordinate product rule identifies the distributional Hessian with its
locally integrable expression. Commuting derivatives and applying the Lamé
relation cancels the mixed term.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Physlib.Distribution
open scoped Space

open MeasureTheory
open scoped SchwartzMap

local notation "D₃" => Physlib.Distribution ℝ (Space 3) ℝ
local notation "T₃" => 𝓢(Space 3, ℝ)

private noncomputable def radialPower (m : ℤ) (x : Space 3) : ℝ := ‖x‖ ^ m

private lemma radialPower_bound (m : ℤ) (hm : -2 ≤ m) :
    Space.IsDistBounded (radialPower m) := Space.IsDistBounded.pow m (by simpa using hm)

private noncomputable def radialComponent (m : ℤ) (i : Fin 3) (x : Space 3) : ℝ :=
  ((m : ℝ) * ‖x‖ ^ (m - 2)) * x i

private lemma radialComponent_bound (m : ℤ) (hm : -1 ≤ m) (i : Fin 3) :
    Space.IsDistBounded (radialComponent m i) := by
  have h := (Space.IsDistBounded.zpow_smul_repr_self (d := 3) (m - 2)
    (by norm_num; omega)).const_fun_smul (m : ℝ)
  change Space.IsDistBounded (fun x : Space 3 => ((m : ℝ) * ‖x‖ ^ (m - 2)) * x i)
  simpa only [← smul_smul, PiLp.smul_apply, smul_eq_mul,
    Space.basis_repr_apply, mul_assoc] using h.pi_comp i

private noncomputable def powerDist (m : ℤ) (hm : -2 ≤ m) : D₃ :=
  Space.distOfFunction (radialPower m) (radialPower_bound m hm)

private lemma derivative_powerDist (m : ℤ) (hm : -1 ≤ m) (i : Fin 3) :
    Space.distDeriv i (powerDist m (by omega)) =
      Space.distOfFunction (radialComponent m i) (radialComponent_bound m hm i) := by
  ext η
  have h := congrArg (fun T : Physlib.Distribution ℝ (Space 3) (EuclideanSpace ℝ (Fin 3)) => T η i)
    (Space.distGrad_distOfFunction_norm_zpow (d := 3) m (by norm_num; omega))
  simp only at h
  rw [Space.distGrad_apply, Space.distOfFunction_eculid_eval] at h
  simp only [PiLp.smul_apply, smul_eq_mul, Space.basis_repr_apply] at h
  exact h

private noncomputable def testPartial (i : Fin 3) (η : T₃) : T₃ :=
  SchwartzMap.evalCLM ℝ (Space 3) ℝ (Space.basis i)
    (SchwartzMap.fderivCLM ℝ (Space 3) ℝ η)

private lemma distDeriv_pairing (i : Fin 3) (u : D₃) (η : T₃) :
    Space.distDeriv i u η = -u (testPartial i η) := by
  rw [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply]
  rfl

private lemma coordinate_leibniz (i j : Fin 3)
    (f g : Space 3 → ℝ) (hf : Space.IsDistBounded f) (hg : Space.IsDistBounded g)
    (hd : Space.distDeriv i (Space.distOfFunction f hf) = Space.distOfFunction g hg) :
    Space.distDeriv i (Space.distOfFunction (fun x => x j * f x)
      (hf.component_mul_isDistBounded j)) =
      (if i = j then (1 : ℝ) else 0) • Space.distOfFunction f hf +
        Space.distOfFunction (fun x => x j * g x) (hg.component_mul_isDistBounded j) := by
  ext η
  let c := Space.coordCLM (d := 3) j
  let P : T₃ := SchwartzMap.smulLeftCLM ℝ c η
  let δ : ℝ := if i = j then 1 else 0
  have hP (x : Space 3) : P x = x j * η x := by
    simp [P, c, Space.coordCLM_apply, Space.coord_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply c.hasTemperateGrowth]
  have hproduct (x : Space 3) : testPartial i P x =
      δ * η x + x j * testPartial i η x := by
    have heq : (P : Space 3 → ℝ) = fun y => c y * η y := by
      funext y
      simpa only [c, Space.coordCLM_apply, Space.coord_apply] using hP y
    change fderiv ℝ (P : Space 3 → ℝ) x (Space.basis i) =
      δ * η x + x j * fderiv ℝ (η : Space 3 → ℝ) x (Space.basis i)
    rw [heq, fderiv_fun_mul c.differentiableAt (η.differentiableAt),
      ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      c, δ, Space.coordCLM_apply, Space.coord_apply, Space.basis_apply]
    ring
  have h := congrArg (fun u : D₃ => u P) hd
  rw [distDeriv_pairing, Space.distOfFunction_apply, Space.distOfFunction_apply] at h
  have htest : (fun x => testPartial i P x * f x) =
      fun x => δ * (η x * f x) + testPartial i η x * (x j * f x) := by
    funext x
    rw [hproduct]
    ring
  have hright : (fun x => P x * g x) = fun x => η x * (x j * g x) := by
    funext x
    rw [hP]
    ring
  simp only [smul_eq_mul, htest, hright] at h
  rw [integral_add ((hf.integrable_space_mul η).const_mul δ)
    ((hf.component_mul_isDistBounded j).integrable_space_mul (testPartial i η)),
    integral_const_mul] at h
  rw [distDeriv_pairing]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Space.distOfFunction_apply]
  linarith only [h]

private lemma derivative_radius (j : Fin 3) :
    Space.distDeriv j (powerDist 1 (by norm_num)) =
      Space.distOfFunction (fun x => x j * radialPower (-1) x)
        ((radialPower_bound (-1) (by norm_num)).component_mul_isDistBounded j) := by
  rw [derivative_powerDist 1 (by norm_num)]
  ext η
  simp only [Space.distOfFunction_apply]
  congr 1
  funext x
  simp [radialComponent, radialPower, mul_comm]

private noncomputable def radialHessianRemainder (i j : Fin 3) (x : Space 3) : ℝ :=
  x j * radialComponent (-1) i x

private lemma radialHessianRemainder_bound (i j : Fin 3) :
    Space.IsDistBounded (radialHessianRemainder i j) :=
  (radialComponent_bound (-1) (by norm_num) i).component_mul_isDistBounded j

private lemma hessian_radius (i j : Fin 3) :
    Space.distDeriv i (Space.distDeriv j (powerDist 1 (by norm_num))) =
      (if i = j then (1 : ℝ) else 0) • powerDist (-1) (by norm_num) +
        Space.distOfFunction (radialHessianRemainder i j) (radialHessianRemainder_bound i j) := by
  rw [derivative_radius]
  exact coordinate_leibniz i j _ _ (radialPower_bound (-1) (by norm_num))
    (radialComponent_bound (-1) (by norm_num) i) (derivative_powerDist (-1) (by norm_num) i)

private noncomputable def kelvinScale (μ ν : ℝ) : ℝ := 16 * Real.pi * μ * (1 - ν)

private lemma kelvin_decomposition (μ ν : ℝ) (F : Fin 3 → ℝ) (x : Space 3) (i : Fin 3) :
    kelvinDisplacement μ ν F x.val i = (kelvinScale μ ν)⁻¹ *
      ((3 - 4 * ν) * F i * radialPower (-1) x -
        ∑ j, F j * radialHessianRemainder i j x) := by
  have hrad : kelvinInvRadius x.val = ‖x‖⁻¹ := by rw [Space.norm_eq]; rfl
  rw [kelvinDisplacement, hrad, kelvinScale, div_eq_mul_inv, mul_comm _ (16 * Real.pi * μ * (1 - ν))⁻¹]
  congr 1
  simp only [radialPower, radialHessianRemainder, radialComponent]
  have hinvcube : ‖x‖ ^ (-3 : ℤ) = (‖x‖⁻¹) ^ (3 : ℕ) :=
    (zpow_neg ‖x‖ (3 : ℤ)).trans (inv_pow ‖x‖ 3).symm
  simp only [show (-(1 : ℤ)) - 2 = -3 by norm_num, Int.cast_neg, Int.cast_one,
    hinvcube, zpow_neg, zpow_one]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma kelvin_dist_bound (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    Space.IsDistBounded (fun x : Space 3 => kelvinDisplacement μ ν F x.val i) := by
  simp_rw [kelvin_decomposition]
  have hl := (radialPower_bound (-1) (by norm_num)).const_mul_fun ((3 - 4 * ν) * F i)
  have hs : Space.IsDistBounded (fun x : Space 3 => ∑ j : Fin 3,
      F j * radialHessianRemainder i j x) :=
    Space.IsDistBounded.sum_fun fun j _ => (radialHessianRemainder_bound i j).const_mul_fun (F j)
  simpa only [sub_eq_add_neg] using (hl.fun_add hs.neg).const_mul_fun (kelvinScale μ ν)⁻¹

private noncomputable def forceDeriv (F : Fin 3 → ℝ) : D₃ →ₗ[ℝ] D₃ :=
  ∑ j, F j • Space.distDeriv j

private lemma forceDeriv_apply (F : Fin 3 → ℝ) (u : D₃) :
    forceDeriv F u = ∑ j, F j • Space.distDeriv j u := by
  simp [forceDeriv, LinearMap.sum_apply]

private lemma forceDeriv_commute (F : Fin 3 → ℝ) (i : Fin 3) (u : D₃) :
    Space.distDeriv i (forceDeriv F u) = forceDeriv F (Space.distDeriv i u) := by
  simp only [forceDeriv_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun t : D₃ => F j • t)
    (Space.distDeriv_commute j i u)

private lemma laplacian_eq_sum (u : D₃) :
    Δᵈ u = ∑ j : Fin 3, Space.distDeriv j (Space.distDeriv j u) := by
  ext η
  simp only [Space.distLaplacian, LinearMap.comp_apply, Space.distDiv_apply_eq_sum_distDeriv,
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Space.distDeriv_apply, Physlib.Distribution.fderivD_apply, Space.distGrad_apply,
    PiLp.neg_apply, neg_neg]

private lemma laplacian_forceDeriv (F : Fin 3 → ℝ) (u : D₃) :
    Δᵈ (forceDeriv F u) = forceDeriv F (Δᵈ u) := by
  simp only [laplacian_eq_sum, forceDeriv_commute, map_sum]

private lemma laplacian_distDeriv (i : Fin 3) (u : D₃) :
    Δᵈ (Space.distDeriv i u) = Space.distDeriv i (Δᵈ u) := by
  simp only [laplacian_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Space.distDeriv_commute i j u, Space.distDeriv_commute i j (Space.distDeriv j u)]

private lemma laplacian_radius : Δᵈ (powerDist 1 (by norm_num)) =
    (2 : ℝ) • powerDist (-1) (by norm_num) := by
  let c : ℝ := ((1 : ℤ) : ℝ) * (((1 - 2 + 3 : ℤ) : ℝ))
  have hc : c = 2 := by norm_num [c]
  have h : Δᵈ (powerDist 1 (by norm_num)) = c • powerDist (-1) (by norm_num) :=
    Space.distLaplacian_distOfFunction_norm_zpow (d := 3) 1 (by decide)
  rwa [hc] at h

private lemma laplacian_inverse_radius : Δᵈ (powerDist (-1) (by norm_num)) =
    (-(4 * Real.pi)) • diracDelta ℝ (0 : Space 3) := by
  have hfun : (fun x : Space 3 => ‖x - 0‖⁻¹) = radialPower (-1) := by
    funext x
    simp only [radialPower, sub_zero, zpow_neg, zpow_one]
  have heq : Space.distOfFunction _ (Space.IsDistBounded.inv_shift (0 : Space 3)) =
      powerDist (-1) (by norm_num) := by
    ext η
    simp only [powerDist, Space.distOfFunction_apply, hfun]
  rw [← heq]
  exact Space.distLaplacian_inv_norm_sub 0

private lemma kelvin_dist_decomposition (μ ν : ℝ) (F : Fin 3 → ℝ) (i : Fin 3) :
    Space.distOfFunction _ (kelvin_dist_bound μ ν F i) =
      (kelvinScale μ ν)⁻¹ •
      (((4 - 4 * ν) * F i) • powerDist (-1) (by norm_num) -
        forceDeriv F (Space.distDeriv i (powerDist 1 (by norm_num)))) := by
  ext η
  let W := powerDist (-1) (by norm_num)
  let R := powerDist 1 (by norm_num)
  let B (j : Fin 3) := Space.distOfFunction _ (radialHessianRemainder_bound i j)
  have hW : W η = ∫ x, η x * radialPower (-1) x := rfl
  have hB (j : Fin 3) : B j η = ∫ x, η x * radialHessianRemainder i j x := rfl
  have hsum : (∑ j, F j * ((if i = j then (1 : ℝ) else 0) * W η)) = F i * W η := by
    classical
    simp [ite_mul, mul_ite]
  have hdir : forceDeriv F (Space.distDeriv i R) η =
      F i * W η + ∑ j, F j * B j η := by
    simp only [forceDeriv_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp_rw [Space.distDeriv_commute i _ R, show ∀ j,
        Space.distDeriv i (Space.distDeriv j R) =
          (if i = j then (1 : ℝ) else 0) • W + B j from hessian_radius i,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, hsum]
  have hfun : (fun x : Space 3 => η x * kelvinDisplacement μ ν F x.val i) =
      fun x => (kelvinScale μ ν)⁻¹ *
        (((3 - 4 * ν) * F i) * (η x * radialPower (-1) x) -
          ∑ j, F j * (η x * radialHessianRemainder i j x)) := by
    funext x
    have hsumMul : η x * (∑ j, F j * radialHessianRemainder i j x) =
        ∑ j, F j * (η x * radialHessianRemainder i j x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [kelvin_decomposition, ← hsumMul]
    ring
  have hleft := ((radialPower_bound (-1) (by norm_num)).integrable_space_mul η).const_mul
    ((3 - 4 * ν) * F i)
  have hterm (j : Fin 3) : Integrable (fun x => F j * (η x * radialHessianRemainder i j x)) :=
    ((radialHessianRemainder_bound i j).integrable_space_mul η).const_mul (F j)
  change (∫ x, η x * kelvinDisplacement μ ν F x.val i) = (kelvinScale μ ν)⁻¹ *
    (((4 - 4 * ν) * F i) * W η - forceDeriv F (Space.distDeriv i R) η)
  rw [hfun, integral_const_mul, integral_sub hleft (integrable_finsetSum _ fun j _ => hterm j),
    integral_const_mul, integral_finsetSum _ (fun j _ => hterm j), ← hW, hdir]
  simp_rw [integral_const_mul, ← hB]
  ring

/-- The classical Kelvin displacement represents a distribution whose Navier
operator is the negative point force, componentwise. -/
theorem kelvin_distributional_navier (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν) :
    ∃ hBound : ∀ i, Space.IsDistBounded (fun x : Space 3 => kelvinDisplacement μ ν F x.val i),
      ∀ i : Fin 3,
        μ • (Δᵈ (Space.distOfFunction _ (hBound i))) +
          (lam + μ) • Space.distDeriv i
            (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hBound j))) =
          (-F i) • diracDelta ℝ (0 : Space 3) := by
  refine ⟨kelvin_dist_bound μ ν F, ?_⟩
  intro i
  let W := powerDist (-1) (by norm_num)
  let R := powerDist 1 (by norm_num)
  let A := (kelvinScale μ ν)⁻¹
  let α := 4 - 4 * ν
  let U (k : Fin 3) := Space.distOfFunction _ (kelvin_dist_bound μ ν F k)
  have hU (k : Fin 3) : U k =
      A • ((α * F k) • W - forceDeriv F (Space.distDeriv k R)) :=
    kelvin_dist_decomposition μ ν F k
  have hΔR : Δᵈ R = (2 : ℝ) • W := laplacian_radius
  have hΔW : Δᵈ W = (-(4 * Real.pi)) • diracDelta ℝ (0 : Space 3) := laplacian_inverse_radius
  have hΔU : Δᵈ (U i) =
      A • ((α * F i) • ((-(4 * Real.pi)) • diracDelta ℝ (0 : Space 3)) -
        (2 : ℝ) • forceDeriv F (Space.distDeriv i W)) := by
    rw [hU, map_smul, map_sub, map_smul, laplacian_forceDeriv, laplacian_distDeriv, hΔR, hΔW]
    simp only [map_smul]
  have hdiv : (∑ j : Fin 3, Space.distDeriv j (U j)) = A • ((α - 2) • forceDeriv F W) := by
    simp_rw [hU, map_smul, map_sub, forceDeriv_commute]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← map_sum (forceDeriv F),
      ← laplacian_eq_sum, hΔR, map_smul, sub_smul, forceDeriv_apply, Finset.smul_sum]
    simp only [map_smul, Finset.smul_sum, smul_smul]
  have hLam' : (lam + μ) * (α - 2) = 2 * μ := by
    dsimp [α]
    linear_combination 2 * hLam
  have hν' : 0 < 1 - ν := by linarith
  have hmass : μ * (A * (α * F i * (-(4 * Real.pi)))) = -F i := by
    dsimp [A, kelvinScale, α]
    field_simp [hμ.ne', Real.pi_ne_zero, hν'.ne'] <;> ring
  change μ • Δᵈ (U i) + (lam + μ) • Space.distDeriv i
      (∑ j : Fin 3, Space.distDeriv j (U j)) = (-F i) • diracDelta ℝ (0 : Space 3)
  rw [hΔU, hdiv, map_smul, map_smul, forceDeriv_commute]
  simp only [smul_sub, smul_smul]
  have hcancel : (lam + μ) * (A * (α - 2)) = μ * (A * 2) := by
    calc
      _ = A * ((lam + μ) * (α - 2)) := by ring
      _ = _ := by rw [hLam']; ring
  rw [hcancel, hmass, sub_add_cancel]

end Coelestis.Elasticity
