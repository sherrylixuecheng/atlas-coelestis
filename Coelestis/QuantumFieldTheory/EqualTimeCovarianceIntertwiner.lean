import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Recovering spatial covariance from the equal-time intertwiner (QF-08 supplement)

Two actions that transform the same intertwined field labels can differ only
by an operator in the equal-time commutant. If that commutant is scalar, the
transported invariant vacuum is a simultaneous spatial eigenvector in the
second representation. If its simultaneous eigenvectors are confined to its
invariant vacuum line, the relative scalar is one. The existing equal-time
moment obstruction then applies with spatial intertwining derived from field
intertwining. The commutant and point-spectrum hypotheses are supplied for
bounded fields. Relativistic continuation and the freeness theorem remain open.
-/

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- A field intertwiner gives exact spatial intertwining when the target
equal-time commutant is scalar and the target only has the vacuum eigenline. -/
theorem equalTime_spatial_intertwining_of_field_intertwining {H K S I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : H ≃ₗᵢ[ℂ] K) (action : S → I → I)
    (V₁ : S → H ≃ₗᵢ[ℂ] H) (V₂ : S → K ≃ₗᵢ[ℂ] K)
    (F₁ : I → H →L[ℂ] H) (F₂ : I → K →L[ℂ] K)
    (Ω₁ : H) (Ω₂ : K) (hΩ₁ : Ω₁ ≠ 0)
    (hFixed₁ : ∀ s, V₁ s Ω₁ = Ω₁) (hFixed₂ : ∀ s, V₂ s Ω₂ = Ω₂)
    (hField : ∀ i x, U (F₁ i x) = F₂ i (U x))
    (hCov₁ : ∀ s i x, V₁ s (F₁ i x) = F₁ (action s i) (V₁ s x))
    (hCov₂ : ∀ s i y, V₂ s (F₂ i y) = F₂ (action s i) (V₂ s y))
    (hComm : ∀ C : K ≃ₗᵢ[ℂ] K, (∀ i y, C (F₂ i y) = F₂ i (C y)) →
      ∃ z : ℂ, ∀ y, C y = z • y)
    (hEigen : ∀ y : K, (∀ s, ∃ z : ℂ, V₂ s y = z • y) →
      ∃ z : ℂ, y = z • Ω₂) :
    ∀ s x, U (V₁ s x) = V₂ s (U x) := by
  let transported (s : S) : K ≃ₗᵢ[ℂ] K := (U.symm.trans (V₁ s)).trans U
  have hTransported (s : S) (i : I) (y : K) :
      transported s (F₂ i y) = F₂ (action s i) (transported s y) := by
    obtain ⟨x, rfl⟩ := U.surjective y
    rw [← hField]
    change U (V₁ s (U.symm (U (F₁ i x)))) =
      F₂ (action s i) (U (V₁ s (U.symm (U x))))
    rw [U.symm_apply_apply, U.symm_apply_apply, hCov₁, hField]
  have hScalar (s : S) : ∃ z : ℂ, ∀ y, V₂ s y = z • transported s y := by
    let C := (V₂ s).trans (transported s).symm
    obtain ⟨z, hz⟩ := hComm C (fun i y => by
      apply (transported s).injective
      change transported s ((transported s).symm (V₂ s (F₂ i y))) =
        transported s (F₂ i ((transported s).symm (V₂ s y)))
      rw [(transported s).apply_symm_apply, hTransported,
        (transported s).apply_symm_apply, hCov₂])
    refine ⟨z, fun y => ?_⟩
    have h := congrArg (transported s) (hz y)
    change transported s ((transported s).symm (V₂ s y)) =
      transported s (z • y) at h
    simpa only [(transported s).apply_symm_apply, map_smul] using h
  have hTransportedFixed (s : S) : transported s (U Ω₁) = U Ω₁ := by
    change U (V₁ s (U.symm (U Ω₁))) = U Ω₁
    rw [U.symm_apply_apply, hFixed₁]
  obtain ⟨p, hp⟩ := hEigen (U Ω₁) fun s => by
    obtain ⟨z, hz⟩ := hScalar s
    exact ⟨z, (hz _).trans (by rw [hTransportedFixed])⟩
  have hFixed (s : S) : V₂ s (U Ω₁) = U Ω₁ := by
    rw [hp, map_smul, hFixed₂]
  have hNonzero : U Ω₁ ≠ 0 := fun h => hΩ₁ (U.injective (h.trans U.map_zero.symm))
  intro s x
  obtain ⟨z, hz⟩ := hScalar s
  have hOne : z = 1 := by
    have h := hz (U Ω₁)
    rw [hFixed, hTransportedFixed] at h
    have hz' : (z - 1) • U Ω₁ = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_right hNonzero)
  have h := hz (U x)
  rw [hOne, one_smul] at h
  change V₂ s (U x) = U (V₁ s (U.symm (U x))) at h
  simpa using h.symm
end Coelestis.QuantumFieldTheory
