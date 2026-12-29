import Coelestis.QuantumFieldTheory.WightmanCovariantUniqueness

/-!
# QF-241 · Two phase-related cyclic realizations

The label action is the circle of unitary complex scalars acting by
multiplication. The two dense orbit maps are the identity and multiplication
by `i`. Their unique cyclic unitary takes `1` to `i`, intertwines the same
circle symmetry, and the target action is strongly continuous.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory.WightmanCovariantUniquenessTest

private noncomputable def ρ : unitary ℂ →* (ℂ ≃ₗ[ℂ] ℂ) :=
  DistribMulAction.toModuleAut ℂ ℂ

private def j₁ : ℂ →ₗ[ℂ] ℂ := LinearMap.id

private noncomputable def j₂ : ℂ →ₗ[ℂ] ℂ := Complex.I • LinearMap.id

private theorem j₂_dense : DenseRange j₂ := by
  apply Function.Surjective.denseRange
  intro z
  refine ⟨-Complex.I * z, ?_⟩
  simp only [j₂, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, ← mul_assoc]
  simp

private theorem gram_eq (a b : ℂ) : ⟪j₁ a, j₁ b⟫_ℂ = ⟪j₂ a, j₂ b⟫_ℂ := by
  simp only [j₁, j₂, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
    inner_smul_right, ← mul_assoc, Complex.conj_I]
  simp

private theorem gram_invariant (g : unitary ℂ) (a b : ℂ) :
    ⟪j₁ (ρ g a), j₁ (ρ g b)⟫_ℂ = ⟪j₁ a, j₁ b⟫_ℂ := by
  change ⟪(g : ℂ) * a, (g : ℂ) * b⟫_ℂ = ⟪a, b⟫_ℂ
  rw [RCLike.inner_apply', RCLike.inner_apply', map_mul]
  have hg : (starRingEnd ℂ) (g : ℂ) * g = 1 := Unitary.star_mul_self_of_mem g.2
  linear_combination (starRingEnd ℂ a * b) * hg

private theorem gram_coeff (a : ℂ) :
    ContinuousAt (fun g => ⟪j₁ (ρ g a), j₁ a⟫_ℂ) 1 := by
  have h : Continuous (fun g : unitary ℂ => ⟪(g : ℂ) * a, a⟫_ℂ) :=
    (continuous_subtypeVal.mul continuous_const).inner continuous_const
  exact h.continuousAt

example : ∃ (V : ℂ ≃ₗᵢ[ℂ] ℂ) (U₁ U₂ : unitary ℂ →* (ℂ ≃ₗᵢ[ℂ] ℂ)),
    V 1 = Complex.I ∧
    (∀ g, V (U₁ g 1) = U₂ g Complex.I ∧ U₂ g Complex.I = Complex.I * (g : ℂ)) ∧
    ∀ y : ℂ, Continuous (fun g => U₂ g y) := by
  obtain ⟨T, ⟨hU₁, _, hV, hIntertwine, _, hStrong₂⟩, _⟩ :=
    wightman_covariant_cyclic_unique_strongly_continuous ρ j₁ j₂ denseRange_id j₂_dense
      gram_eq gram_invariant gram_coeff
  have hOne : T.2.2 1 = Complex.I := by
    simpa [j₁, j₂, smul_eq_mul] using hV 1
  refine ⟨T.2.2, T.1, T.2.1, hOne, ?_, hStrong₂⟩
  intro g
  have hCross : T.2.2 (T.1 g 1) = T.2.1 g Complex.I := by
    rw [hIntertwine, hOne]
  refine ⟨hCross, hCross.symm.trans ?_⟩
  change T.2.2 (T.1 g (j₁ 1)) = Complex.I * (g : ℂ)
  rw [hU₁, hV]
  change Complex.I * ((g : ℂ) * 1) = Complex.I * (g : ℂ)
  rw [mul_one]

end Coelestis.QuantumFieldTheory.WightmanCovariantUniquenessTest
