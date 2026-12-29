import Coelestis.Astrophysics.BGVManifoldParent

/-!
# Checks for the Lorentzian BGV statement (AC-12)

In the flat two-dimensional tangent model, a rest observer can measure both
a future null velocity and a different future unit timelike velocity. The
two measured Lorentz factors are 1 and 5/4 respectively. A parallel
observer section gives zero directional expansion in the manifold formula.
-/

set_option autoImplicit false

open Bundle Manifold
open Coelestis.Astrophysics PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff

namespace Coelestis.Astrophysics.Test

noncomputable section

local instance minkowskiPlane : PseudoInnerProductSpace ℝ (ℝ × ℝ) :=
  PseudoInnerProductSpace.prodDiff ℝ ℝ

private theorem minkowski_pairing (u v : ℝ × ℝ) :
    pseudoInner ℝ u v = u.1 * v.1 - u.2 * v.2 := by
  change PseudoInnerProductSpace.prodDiffSL ℝ ℝ u v = _
  simp only [PseudoInnerProductSpace.prodDiffSL_apply, Real.inner_apply]

example : ∃ U V : ℝ × ℝ, pseudoInner ℝ U U = 1 ∧ IsFutureCausal U V ∧
    pseudoInner ℝ V V = 0 ∧ pseudoInner ℝ U V = 1 := by
  refine ⟨(1, 0), (1, 1), ?_, ?_, ?_, ?_⟩
  · norm_num [minkowski_pairing]
  · exact ⟨⟨by norm_num [minkowski_pairing], by simp⟩, by norm_num [minkowski_pairing]⟩
  · norm_num [minkowski_pairing]
  · norm_num [minkowski_pairing]

example : ∃ U V : ℝ × ℝ, pseudoInner ℝ U U = 1 ∧ IsFutureTimelike U V ∧
    pseudoInner ℝ V V = 1 ∧ U ≠ V ∧ pseudoInner ℝ U V = 5 / 4 := by
  refine ⟨(1, 0), (5 / 4, 3 / 4), ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [minkowski_pairing]
  · constructor
    · change 0 < pseudoInner ℝ ((5 / 4 : ℝ), (3 / 4 : ℝ)) (5 / 4, 3 / 4)
      norm_num [minkowski_pairing]
    · norm_num [minkowski_pairing]
  · norm_num [minkowski_pairing]
  · intro h
    have hFirst := congrArg Prod.fst h
    norm_num at hFirst
  · norm_num [minkowski_pairing]

example (γ : ℝ) (hγ : 0 < γ) :
    let U : ℝ × ℝ := ((γ + γ⁻¹) / 2, (γ⁻¹ - γ) / 2)
    pseudoInner ℝ U U = 1 ∧ pseudoInner ℝ U (1, 1) = γ := by
  dsimp only
  simp only [minkowski_pairing]
  constructor
  · field_simp [hγ.ne'] <;> ring
  · ring

/-- Scalar check for a null ray with affine past endpoint `-1` in a flat half-space.
For `V = (1,1)`, the observer `U = ((γ + γ⁻¹)/2,(γ⁻¹ - γ)/2)` has unit
square and pairs with `V` to give `γ(t) = (1+t)⁻¹`. The resulting average is one
on every segment from `a > -1` to zero. -/
example (a : ℝ) (ha : -1 < a) (haZero : a < 0) :
    (∫ t in a..0, -deriv (fun s : ℝ ↦ (1 + s)⁻¹) t / ((1 + t)⁻¹) ^ 2) = -a := by
  calc
    _ = ∫ _ in a..0, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le haZero.le] at ht
      have hDenom : 1 + t ≠ 0 := by linarith [ht.1]
      have hLine : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hDeriv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t :=
        hLine.fun_inv hDenom
      change -deriv (fun s : ℝ ↦ (1 + s)⁻¹) t / ((1 + t)⁻¹) ^ 2 = 1
      rw [hDeriv.deriv]
      field_simp [hDenom]
    _ = -a := by simp [intervalIntegral.integral_const, smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]

local notation "Dg" => pseudoLeviCivitaConnection I M

example (v : TangentBundle I M) (U : ∀ t, TangentSpace I ((Dg).maximalGeodesic v t))
    (hParallel : (Dg).IsParallelOn ((Dg).maximalGeodesic v) ((Dg).geodesicDomain v) U)
    (t : ℝ) (ht : t ∈ (Dg).geodesicDomain v) : bgvManifoldExpansion v U t = 0 := by
  let c := (Dg).maximalGeodesic v
  let D := (Dg).geodesicDomain v
  let V : TangentSpace I (c t) := (velocityWithin I c D t).2
  change -pseudoInner ℝ ((Dg).covDerivWithin c D U t) V /
    (pseudoInner ℝ (U t) V ^ 2 - pseudoInner ℝ v.2 v.2) = 0
  rw [hParallel.2 t ht, pseudoInner_zero_left (𝕜 := ℝ) V, neg_zero, zero_div]

end

end Coelestis.Astrophysics.Test
