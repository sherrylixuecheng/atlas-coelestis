import Coelestis.QuantumFieldTheory.RindlerKMSOfNoInternalFlow

/-! Tests for QF-90. The theorem elaborates against the QF-88 hypotheses, and at acceleration
`a = 2π` it returns a KMS state of unit inverse temperature (known answer `2π/2π = 1`).
A full non-vacuity witness would need a covariant vacuum representation with positive energy,
modular covariance and no internal flow; no such model is constructed in Hilbert6 or in this
repository (the QF-88 tests also stop short of one), so none is given here. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory.RindlerKMSOfNoInternalFlow

open Hilbert6 Coelestis.QuantumFieldTheory Hilbert6.AQFT Hilbert6.AQFT.HaagKastler
  Hilbert6.GNS Hilbert6.Modular
open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)

set_option maxHeartbeats 800000 in
/-- At `a = 2π` the boost flow is KMS at inverse temperature `1`. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
    (hRep : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (hMC : N.IsWedgeModularCovariant π hΩ C hC)
    (hNoInternal : ∀ X : H ≃ₗᵢ[ℂ] H, N.IsInternalSymmetry π Ω X →
      (∀ (a : SpacetimeModel) (ψ : H), X (U (translationSub a) ψ) = U (translationSub a) (X ψ)) →
      X = LinearIsometryEquiv.refl ℂ H) :
    ∃ α : ℝ → (modularAlgebra (N.regionVonNeumann π rightWedge) ≃⋆ₐ[ℂ]
        modularAlgebra (N.regionVonNeumann π rightWedge)),
      IsKMSState α 1
        (vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1) := by
  obtain ⟨α, -, -, hKMS⟩ := rightWedge_kms_of_noInternalFlow hRep hΩ C hC hΩ1 hMC
    (fun X _ _ hInt hTr _ t => hNoInternal (X t) (hInt t) (hTr t))
    (2 * Real.pi) (by positivity)
  have hWidth : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  exact ⟨α, hWidth ▸ hKMS⟩

set_option maxHeartbeats 800000 in
/-- Known answer at acceleration `a = π`: inverse temperature `2π/π = 2`. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
    (hRep : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (hMC : N.IsWedgeModularCovariant π hΩ C hC)
    (hNoInternal : ∀ X : H ≃ₗᵢ[ℂ] H, N.IsInternalSymmetry π Ω X →
      (∀ (a : SpacetimeModel) (ψ : H), X (U (translationSub a) ψ) = U (translationSub a) (X ψ)) →
      X = LinearIsometryEquiv.refl ℂ H) :
    ∃ α : ℝ → (modularAlgebra (N.regionVonNeumann π rightWedge) ≃⋆ₐ[ℂ]
        modularAlgebra (N.regionVonNeumann π rightWedge)),
      IsKMSState α 2
        (vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1) := by
  obtain ⟨α, -, -, hKMS⟩ := rightWedge_kms_of_noInternalFlow hRep hΩ C hC hΩ1 hMC
    (fun X _ _ hInt hTr _ t => hNoInternal (X t) (hInt t) (hTr t))
    Real.pi Real.pi_pos
  have hWidth : 2 * Real.pi / Real.pi = 2 := by field_simp [Real.pi_pos.ne']
  exact ⟨α, hWidth ▸ hKMS⟩

end CoelestisTest.QuantumFieldTheory.RindlerKMSOfNoInternalFlow
