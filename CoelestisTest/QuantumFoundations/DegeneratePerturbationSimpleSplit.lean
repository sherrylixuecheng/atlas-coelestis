import Coelestis.QuantumFoundations.DegeneratePerturbationSimpleSplit
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # QM-07 · A true two-fold level with nonzero mixing

At zero perturbation, the two-dimensional block has energy zero and the
one-dimensional complement has energy −1. The projected perturbation on
the degenerate block has simple slopes 0 and 1. At the slope-zero branch,
the off-diagonal coupling to the complement is one, so the complementary
amplitude has derivative one although the energy derivative is zero. -/

set_option autoImplicit false

open Coelestis.QuantumFoundations
open scoped Topology InnerProductSpace

namespace CoelestisTest.QuantumFoundations.DegeneratePerturbationSimpleSplitTest

private abbrev G := EuclideanSpace ℝ (Fin 2)
private noncomputable def b := EuclideanSpace.basisFun (Fin 2) ℝ
private noncomputable def A : G →L[ℝ] G := (innerSL ℝ (b 1)).smulRight (b 1)
private noncomputable def B : ℝ →L[ℝ] G := ContinuousLinearMap.toSpanSingleton ℝ (b 0)
private noncomputable def C : G →L[ℝ] ℝ := innerSL ℝ (b 0)
private def D₀ : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ

private theorem hA_sym (x y : G) : ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
  simp only [A, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x (b 1)]
  ring

private theorem hA_zero : A (b 0) = (0 : ℝ) • b 0 := by
  have hb : ⟪b 1, b 0⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (by decide)
  simp [A, hb]

private theorem hA_simple (x : G) (hx : A x = (0 : ℝ) • x) :
    ∃ a : ℝ, x = a • b 0 := by
  have hb₁ : b 1 ≠ 0 := b.orthonormal.ne_zero 1
  have hpart : ⟪b 1, x⟫_ℝ • b 1 = 0 := by simpa [A] using hx
  have hCoord : ⟪b 1, x⟫_ℝ = 0 := (smul_eq_zero.mp hpart).resolve_right hb₁
  refine ⟨⟪b 0, x⟫_ℝ, ?_⟩
  conv_lhs => rw [← b.sum_repr' x]
  simp only [Fin.sum_univ_two, hCoord, zero_smul, add_zero]

private theorem hSep : ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ - D₀).IsInvertible := by
  simpa [D₀] using
    (show (ContinuousLinearMap.id ℝ ℝ).IsInvertible from ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩)

/-- A nonzero complementary response is recovered on the zero-slope branch. -/
example : ∃ u : ℝ → G, ∃ z e : ℝ → ℝ,
    u 0 = b 0 ∧ e 0 = 0 ∧ z 0 = 0 ∧ HasDerivAt e 0 0 ∧ HasDerivAt z 1 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      t • (A (u t) + B (z t)) = e t • u t ∧ -z t + t * C (u t) = e t * z t := by
  obtain ⟨u, z, e, hu, hz, he, _, _, _, hSlope, hMix, hLocal⟩ :=
    exists_degenerate_simple_split_branch A B C D₀ 0 0 0 (b 0)
      hSep hA_sym (b.orthonormal.ne_zero 0) hA_zero hA_simple
  have hC : C (b 0) = 1 := by
    rw [C, innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 0]
    norm_num
  refine ⟨u, z, e, hu, he, hz, hSlope, ?_, ?_⟩
  · simpa [D₀, hC] using hMix
  · filter_upwards [hLocal] with t ht
    exact ⟨by simpa using ht.1, by simpa [D₀, smul_eq_mul] using ht.2.1⟩

end CoelestisTest.QuantumFoundations.DegeneratePerturbationSimpleSplitTest
