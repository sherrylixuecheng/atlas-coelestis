import Coelestis.QuantumFieldTheory.VacuumOperatorCovariance

open Coelestis.QuantumFieldTheory

open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H))
    (hCyc : GNS.IsCyclicVector π Ω)
    (hU : ∀ (L : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier),
      U L (π a Ω) = π (N.action L a) Ω)
    (L : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier) :
    U L (π a 0) = π (N.action L a) (U L 0) :=
  vacuum_full_operator_covariance π Ω U hCyc hU L a 0

-- On a general vacuum-orbit vector, covariance also transports the second observable.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H))
    (hCyc : GNS.IsCyclicVector π Ω)
    (hU : ∀ (L : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier),
      U L (π a Ω) = π (N.action L a) Ω)
    (L : InhomogeneousLorentzGroup) (a b : N.quasilocal.carrier) :
    U L (π a (π b Ω)) = π (N.action L a) (π (N.action L b) Ω) := by
  rw [vacuum_full_operator_covariance π Ω U hCyc hU L a (π b Ω), hU L b]
