import LeanSolid.Plane.Airy.Definitions
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic

/-!
# EA-57 · An Airy potential is unique up to an affine term

Two C² scalar Airy potentials on an open convex planar domain have the same
normal and shear stresses exactly when their difference is affine on that
domain. Equality of stresses forces the difference to have zero Hessian,
so convex derivative uniqueness gives a constant gradient and then an affine
function. Affine terms have zero second derivatives. The empty domain is included.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy
open scoped Topology

local notation "V₂" => LeanSolid.Math.Vector 2

private lemma airy_partial_congr_on {Ω : Set V₂} (hOpen : IsOpen Ω)
    {f g : V₂ → ℝ} (hEq : Set.EqOn f g Ω) (i : Fin 2) :
    Set.EqOn (partialDeriv f i) (partialDeriv g i) Ω := by
  intro x hx
  have hNear : f =ᶠ[𝓝 x] g := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hEq hy
  unfold partialDeriv
  rw [hNear.fderiv_eq]

private lemma airy_partial_sub_at {f g : V₂ → ℝ} {x : V₂}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    partialDeriv (fun y => f y - g y) i x = partialDeriv f i x - partialDeriv g i x := by
  unfold partialDeriv
  rw [fderiv_fun_sub hf hg]
  rfl

private lemma airy_linear_coordinate (D : V₂ →L[ℝ] ℝ) (x : V₂) :
    D x = D (Pi.single 0 1) * x 0 + D (Pi.single 1 1) * x 1 := by
  have hExpand : x = x 0 • (Pi.single 0 1 : V₂) + x 1 • (Pi.single 1 1 : V₂) := by
    funext i
    fin_cases i <;> simp
  conv_lhs => rw [hExpand]
  simp only [map_add, map_smul, smul_eq_mul, mul_comm]

private lemma airy_fderiv_ext {D E : V₂ →L[ℝ] ℝ}
    (h : ∀ i : Fin 2, D (Pi.single i 1) = E (Pi.single i 1)) : D = E := by
  ext x
  rw [airy_linear_coordinate D x, airy_linear_coordinate E x, h 0, h 1]

/-- The affine functions are exactly the differences between classical Airy
potentials with the same stress on an open convex plane. -/
theorem airy_equal_stress_iff_affine_difference_on_convex {Ω : Set V₂}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (φ ψ : V₂ → ℝ)
    (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiffOn ℝ 2 ψ Ω) :
    (∀ x ∈ Ω, normalStressX φ x = normalStressX ψ x ∧ normalStressY φ x = normalStressY ψ x ∧
      shearStress φ x = shearStress ψ x) ↔
      ∃ (b : ℝ) (a : V₂), ∀ x ∈ Ω, φ x - ψ x = b + a 0 * x 0 + a 1 * x 1 := by
  let w : V₂ → ℝ := fun x => φ x - ψ x
  have hw : ContDiffOn ℝ 2 w Ω := hφ.sub hψ
  have hPart {f : V₂ → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (i : Fin 2) :
      ContDiffOn ℝ 1 (partialDeriv f i) Ω :=
    (hf.fderiv_of_isOpen hOpen (by norm_num)).clm_apply contDiffOn_const
  have hDiff {f : V₂ → ℝ} (hf : ContDiffOn ℝ 1 f Ω) {x : V₂} (hx : x ∈ Ω) :
      DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hSub (i : Fin 2) : Set.EqOn (partialDeriv w i)
      (fun x => partialDeriv φ i x - partialDeriv ψ i x) Ω :=
    fun x hx => airy_partial_sub_at (hDiff (hφ.of_le (by norm_num)) hx)
      (hDiff (hψ.of_le (by norm_num)) hx) i
  have hSecondSub (x : V₂) (hx : x ∈ Ω) (i j : Fin 2) :
      partialDeriv (partialDeriv w i) j x =
        partialDeriv (partialDeriv φ i) j x - partialDeriv (partialDeriv ψ i) j x :=
    (airy_partial_congr_on hOpen (hSub i) j hx).trans
      (airy_partial_sub_at (hDiff (hPart hφ i) hx) (hDiff (hPart hψ i) hx) j)
  have hStressZero : (∀ x ∈ Ω, normalStressX φ x = normalStressX ψ x ∧
      normalStressY φ x = normalStressY ψ x ∧ shearStress φ x = shearStress ψ x) ↔
      ∀ x ∈ Ω, ∀ i j, partialDeriv (partialDeriv w i) j x = 0 := by
    constructor
    · intro h x hx i j
      obtain ⟨hX, hY, hS⟩ := h x hx
      have hMixed : partialDeriv (partialDeriv w 0) 1 x = 0 := by
        rw [hSecondSub x hx 0 1, sub_eq_zero]
        exact neg_injective hS
      fin_cases i <;> fin_cases j
      · change partialDeriv (partialDeriv w 0) 0 x = 0
        rw [hSecondSub x hx 0 0, sub_eq_zero]
        exact hY
      · exact hMixed
      · change partialDeriv (partialDeriv w 1) 0 x = 0
        rw [partial_partial_comm_at (hw.contDiffAt (hOpen.mem_nhds hx)) 1 0]
        exact hMixed
      · change partialDeriv (partialDeriv w 1) 1 x = 0
        rw [hSecondSub x hx 1 1, sub_eq_zero]
        exact hX
    · intro h x hx
      have hEqual (i j : Fin 2) :
          partialDeriv (partialDeriv φ i) j x = partialDeriv (partialDeriv ψ i) j x := by
        have hZero := h x hx i j
        rwa [hSecondSub x hx i j, sub_eq_zero] at hZero
      exact ⟨hEqual 1 1, hEqual 0 0, congrArg Neg.neg (hEqual 0 1)⟩
  rw [hStressZero]
  constructor
  · intro hHessian
    by_cases hNonempty : Ω.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hNonempty
      let A : V₂ →L[ℝ] ℝ := fderiv ℝ w x₀
      let a : V₂ := fun i => A (Pi.single i 1)
      let b : ℝ := w x₀ - A x₀
      have hGrad (x : V₂) (hx : x ∈ Ω) (i : Fin 2) : partialDeriv w i x = a i := by
        refine hConvex.is_const_of_fderivWithin_eq_zero
          ((hPart hw i).differentiableOn one_ne_zero) (fun z hz => ?_) hx hx₀
        rw [fderivWithin_of_isOpen hOpen hz]
        exact airy_fderiv_ext (fun j => hHessian z hz i j)
      have hAffine (x : V₂) : HasFDerivAt (fun y => b + A y) A x := A.hasFDerivAt.const_add _
      have hEq : Set.EqOn w (fun y => b + A y) Ω := by
        refine hConvex.eqOn_of_fderivWithin_eq
          (fun x hx => (hDiff (hw.of_le (by norm_num)) hx).differentiableWithinAt)
          (fun x _ => (hAffine x).differentiableAt.differentiableWithinAt)
          hOpen.uniqueDiffOn (fun x hx => ?_) hx₀ (by dsimp [b]; ring)
        rw [fderivWithin_of_isOpen hOpen hx, fderivWithin_of_isOpen hOpen hx, (hAffine x).fderiv]
        exact airy_fderiv_ext (hGrad x hx)
      refine ⟨b, a, fun x hx => ?_⟩
      change w x = b + a 0 * x 0 + a 1 * x 1
      simp only [hEq hx, airy_linear_coordinate A x, a, add_assoc]
    · exact ⟨0, 0, fun x hx => (hNonempty ⟨x, hx⟩).elim⟩
  · rintro ⟨b, a, hAffine⟩ x hx i j
    let A : V₂ →L[ℝ] ℝ := a 0 • ContinuousLinearMap.proj 0 + a 1 • ContinuousLinearMap.proj 1
    have hEq : Set.EqOn w (fun y => b + A y) Ω := by
      intro y hy
      change φ y - ψ y = b + A y
      rw [hAffine y hy]
      simp [A, add_assoc]
    have hFirst : Set.EqOn (partialDeriv w i) (fun _ => A (Pi.single i 1)) Ω := by
      intro y hy
      have hDeriv : HasFDerivAt (fun z => b + A z) A y := A.hasFDerivAt.const_add _
      rw [airy_partial_congr_on hOpen hEq i hy]
      unfold partialDeriv
      rw [hDeriv.fderiv]
    rw [airy_partial_congr_on hOpen hFirst j hx, partial_const]

end Coelestis.Elasticity
