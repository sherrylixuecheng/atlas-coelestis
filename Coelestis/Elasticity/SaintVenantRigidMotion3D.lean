import LeanSolid.LinearElasticity.SmallStrain
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EA-61 · Saint–Venant uniqueness modulo infinitesimal rigid motion

For componentwise C² displacements on an open convex subset of three-dimensional
Cartesian space, equality of small strain is equivalent to a difference by a
constant translation and a skew linear map. The statement also includes the empty
domain. Differentiated gradient skew symmetry and commutation kill the Hessian;
convex derivative uniqueness then makes the displacement difference affine.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity
open scoped Topology

local notation "V₃" => LeanSolid.Math.Vector 3

private lemma derivative_eq_coordinate_sum (D : V₃ →L[ℝ] ℝ) (x : V₃) :
    D x = ∑ j : Fin 3, D (Pi.single j 1) * x j := by
  have hExpand : (∑ j : Fin 3, x j • (Pi.single j 1 : V₃)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, mul_ite]
  conv_lhs => rw [← hExpand]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma derivative_eq_of_coordinate_eq (D E : V₃ →L[ℝ] ℝ)
    (h : ∀ j : Fin 3, D (Pi.single j 1) = E (Pi.single j 1)) : D = E := by
  ext x
  rw [derivative_eq_coordinate_sum D x, derivative_eq_coordinate_sum E x]
  simp only [h]

private lemma zero_symmetric_gradient_hessian_on {Ω : Set V₃} (hOpen : IsOpen Ω)
    (w : Fin 3 → V₃ → ℝ) (hSmooth : ∀ i, ContDiffOn ℝ 2 (w i) Ω)
    (hSkew : ∀ x ∈ Ω, ∀ i j, partialDeriv (w i) j x = -partialDeriv (w j) i x)
    {x : V₃} (hx : x ∈ Ω) (i j k : Fin 3) :
    partialDeriv (partialDeriv (w i) j) k x = 0 := by
  have hDerivSkew (a b c : Fin 3) :
      partialDeriv (partialDeriv (w a) b) c x = -partialDeriv (partialDeriv (w b) a) c x := by
    have hEq : partialDeriv (w a) b =ᶠ[𝓝 x] fun z => -partialDeriv (w b) a z := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hSkew z hz a b
    change fderiv ℝ (partialDeriv (w a) b) x (Pi.single c 1) =
      -fderiv ℝ (partialDeriv (w b) a) x (Pi.single c 1)
    rw [hEq.fderiv_eq, fderiv_fun_neg]
    rfl
  have hComm (a b c : Fin 3) :
      partialDeriv (partialDeriv (w a) b) c x = partialDeriv (partialDeriv (w a) c) b x :=
    partial_partial_comm_at ((hSmooth a).contDiffAt (hOpen.mem_nhds hx)) b c
  linarith [hDerivSkew i j k, hComm j i k, hDerivSkew j k i, hComm k j i,
    hDerivSkew k i j, hComm i k j]

private lemma hasFDerivAt_affine_matrix_row (b : V₃) (W : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 3) (x : V₃) :
    HasFDerivAt (fun y => (b + W.mulVec y) i)
      (∑ j : Fin 3, W i j • (ContinuousLinearMap.proj j : V₃ →L[ℝ] ℝ)) x := by
  let D : V₃ →L[ℝ] ℝ := ∑ j : Fin 3, W i j • ContinuousLinearMap.proj j
  have hAffine : (fun y => (b + W.mulVec y) i) = fun y => b i + D y := by
    funext y
    simp [D, Matrix.mulVec, dotProduct]
  rw [hAffine]
  exact D.hasFDerivAt.const_add _

/-- The classical displacement realizing a small strain on an open convex set is
unique up to an infinitesimal rigid motion. -/
theorem saintVenant_equal_strain_iff_rigid_motion_3d {Ω : Set V₃}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (u v : V₃ → V₃)
    (hu : ∀ i, ContDiffOn ℝ 2 (fun x => u x i) Ω)
    (hv : ∀ i, ContDiffOn ℝ 2 (fun x => v x i) Ω) :
    (∀ x ∈ Ω, ∀ i j, strainField u x i j = strainField v x i j) ↔
      ∃ (b : V₃) (W : Matrix (Fin 3) (Fin 3) ℝ),
        (∀ i j, W i j = -W j i) ∧ ∀ x ∈ Ω, u x - v x = b + W.mulVec x := by
  let w (i : Fin 3) (x : V₃) : ℝ := u x i - v x i
  have hSmooth (i : Fin 3) : ContDiffOn ℝ 2 (w i) Ω := (hu i).sub (hv i)
  have hDiff {f : V₃ → ℝ} (hf : ContDiffOn ℝ 2 f Ω) {x : V₃} (hx : x ∈ Ω) :
      DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by norm_num)
  have hStrainSub (x : V₃) (hx : x ∈ Ω) (i j : Fin 3) :
      strainField u x i j - strainField v x i j =
        (1 / 2 : ℝ) * (partialDeriv (w i) j x + partialDeriv (w j) i x) := by
    have hPartial (a b : Fin 3) : partialDeriv (w a) b x =
        partialDeriv (fun y => u y a) b x - partialDeriv (fun y => v y a) b x := by
      unfold w partialDeriv
      rw [fderiv_fun_sub (hDiff (hu a) hx) (hDiff (hv a) hx)]
      rfl
    rw [strainField_apply, strainField_apply, hPartial i j, hPartial j i]
    ring
  constructor
  · intro hEqual
    by_cases hNonempty : Ω.Nonempty
    · obtain ⟨a, ha⟩ := hNonempty
      have hSkew (x : V₃) (hx : x ∈ Ω) (i j : Fin 3) :
          partialDeriv (w i) j x = -partialDeriv (w j) i x := by
        linarith [hStrainSub x hx i j, hEqual x hx i j]
      have hGradConstant (i j : Fin 3) (x : V₃) (hx : x ∈ Ω) :
          partialDeriv (w i) j x = partialDeriv (w i) j a := by
        have hGradSmooth : ContDiffOn ℝ 1 (partialDeriv (w i) j) Ω :=
          ((hSmooth i).fderiv_of_isOpen hOpen (by norm_num)).clm_apply contDiffOn_const
        refine hConvex.is_const_of_fderivWithin_eq_zero
          (hGradSmooth.differentiableOn one_ne_zero) (fun y hy => ?_) hx ha
        rw [fderivWithin_of_isOpen hOpen hy]
        apply derivative_eq_of_coordinate_eq
        intro k
        change partialDeriv (partialDeriv (w i) j) k y = 0
        exact zero_symmetric_gradient_hessian_on hOpen w hSmooth hSkew hy i j k
      let W : Matrix (Fin 3) (Fin 3) ℝ := fun i j => partialDeriv (w i) j a
      let b : V₃ := fun i => w i a - (W.mulVec a) i
      refine ⟨b, W, hSkew a ha, fun x hx => ?_⟩
      funext i
      change w i x = (b + W.mulVec x) i
      have hAffineDiff (y : V₃) := hasFDerivAt_affine_matrix_row b W i y
      refine hConvex.eqOn_of_fderivWithin_eq
        (fun y hy => (hDiff (hSmooth i) hy).differentiableWithinAt)
        (fun y _ => (hAffineDiff y).differentiableAt.differentiableWithinAt)
        hOpen.uniqueDiffOn (fun y hy => ?_) ha (by change w i a = w i a - _ + _; ring) hx
      rw [fderivWithin_of_isOpen hOpen hy, fderivWithin_of_isOpen hOpen hy,
        (hAffineDiff y).fderiv]
      apply derivative_eq_of_coordinate_eq
      intro j
      change partialDeriv (w i) j y = _
      rw [hGradConstant i j y hy]
      simp [W, Pi.single_apply, mul_ite]
    · exact ⟨0, 0, by simp, fun x hx => (hNonempty ⟨x, hx⟩).elim⟩
  · rintro ⟨b, W, hSkew, hAffine⟩ x hx i j
    have hPartial (a k : Fin 3) : partialDeriv (w a) k x = W a k := by
      have hEq : w a =ᶠ[𝓝 x] fun y => (b + W.mulVec y) a := by
        filter_upwards [hOpen.mem_nhds hx] with y hy
        exact congrFun (hAffine y hy) a
      unfold partialDeriv
      rw [hEq.fderiv_eq, (hasFDerivAt_affine_matrix_row b W a x).fderiv]
      simp [Pi.single_apply, mul_ite]
    apply sub_eq_zero.mp
    rw [hStrainSub x hx i j, hPartial i j, hPartial j i, hSkew i j, neg_add_cancel, mul_zero]

end Coelestis.Elasticity
