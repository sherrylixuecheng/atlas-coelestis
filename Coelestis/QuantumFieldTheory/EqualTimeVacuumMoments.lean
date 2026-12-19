import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Equal-time vacuum moments under unitary intertwining (QF-69)

This is an algebraic step in the Hall–Wightman argument associated with
Haag's theorem (QF-08). An intertwiner of the equal-time spatial symmetries
takes a normalized invariant vacuum to the unique invariant vacuum line, so
the vacua differ by a phase after transport. For bounded equal-time field
operators intertwined by the same map, induction transports ordered words
and the phase cancels from the vacuum matrix element.

Exact intertwining of the spatial symmetries and the invariant vacuum line
are hypotheses. The relativistic continuum theorem also requires a treatment
of unbounded fields, continuation from equal times and a freeness criterion.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Intertwined spatial symmetries identify the normalized invariant vacua up to phase. -/
theorem equalTimeVacuum_phase {S : Type*} (U : H ≃ₗᵢ[ℂ] K)
    (spatial₁ : S → H ≃ₗᵢ[ℂ] H) (spatial₂ : S → K ≃ₗᵢ[ℂ] K)
    (vacuum₁ : H) (vacuum₂ : K) (norm₁ : ‖vacuum₁‖ = 1) (norm₂ : ‖vacuum₂‖ = 1)
    (intertwines : ∀ s v, U (spatial₁ s v) = spatial₂ s (U v))
    (fixed₁ : ∀ s, spatial₁ s vacuum₁ = vacuum₁)
    (fixedLine₂ : ∀ w, (∀ s, spatial₂ s w = w) → ∃ z : ℂ, w = z • vacuum₂) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ U vacuum₁ = z • vacuum₂ := by
  obtain ⟨z, hz⟩ := fixedLine₂ (U vacuum₁) fun s => by
    rw [← intertwines, fixed₁]
  refine ⟨z, ?_, hz⟩
  have hu : ‖U vacuum₁‖ = 1 := (U.norm_map vacuum₁).trans norm₁
  rwa [hz, norm_smul, norm₂, mul_one] at hu

/-- A unitary intertwiner identifying the vacua up to phase preserves all ordered moments. -/
theorem equalTimeField_vacuum_moments {ι : Type*} (U : H ≃ₗᵢ[ℂ] K)
    (field₁ : ι → H →L[ℂ] H) (field₂ : ι → K →L[ℂ] K)
    (vacuum₁ : H) (vacuum₂ : K)
    (intertwines : ∀ i v, U (field₁ i v) = field₂ i (U v))
    (vacuumPhase : ∃ z : ℂ, ‖z‖ = 1 ∧ U vacuum₁ = z • vacuum₂)
    (word : List ι) :
    ⟪vacuum₁, word.foldr (fun i v => field₁ i v) vacuum₁⟫_ℂ =
      ⟪vacuum₂, word.foldr (fun i v => field₂ i v) vacuum₂⟫_ℂ := by
  obtain ⟨z, hz, hVacuum⟩ := vacuumPhase
  have hWord : U (word.foldr (fun i v => field₁ i v) vacuum₁) =
      z • word.foldr (fun i v => field₂ i v) vacuum₂ := by
    induction word with
    | nil => exact hVacuum
    | cons i rest ih =>
      simp only [List.foldr_cons, intertwines, ih, ContinuousLinearMap.map_smul]
  rw [← U.inner_map_map, hVacuum, hWord, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.conj_mul', hz]
  simp

/-- A differing equal-time moment rules out a unitary intertwining both operator families. -/
theorem no_equalTimeIntertwiner_of_vacuum_moment_ne {S ι : Type*}
    (spatial₁ : S → H ≃ₗᵢ[ℂ] H) (spatial₂ : S → K ≃ₗᵢ[ℂ] K)
    (field₁ : ι → H →L[ℂ] H) (field₂ : ι → K →L[ℂ] K)
    (vacuum₁ : H) (vacuum₂ : K) (norm₁ : ‖vacuum₁‖ = 1) (norm₂ : ‖vacuum₂‖ = 1)
    (fixed₁ : ∀ s, spatial₁ s vacuum₁ = vacuum₁)
    (fixedLine₂ : ∀ w, (∀ s, spatial₂ s w = w) → ∃ z : ℂ, w = z • vacuum₂)
    (word : List ι)
    (momentsDiffer : ⟪vacuum₁, word.foldr (fun i v => field₁ i v) vacuum₁⟫_ℂ ≠
      ⟪vacuum₂, word.foldr (fun i v => field₂ i v) vacuum₂⟫_ℂ) :
    ¬ ∃ U : H ≃ₗᵢ[ℂ] K, (∀ s v, U (spatial₁ s v) = spatial₂ s (U v)) ∧
      (∀ i v, U (field₁ i v) = field₂ i (U v)) := by
  rintro ⟨U, hSpatial, hField⟩
  have hPhase := equalTimeVacuum_phase U spatial₁ spatial₂ vacuum₁ vacuum₂
    norm₁ norm₂ hSpatial fixed₁ fixedLine₂
  exact momentsDiffer (equalTimeField_vacuum_moments U field₁ field₂ vacuum₁ vacuum₂
    hField hPhase word)

end Coelestis.QuantumFieldTheory
