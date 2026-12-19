import Coelestis.QuantumFieldTheory.ReehSchliederVacuumSeparating

open Coelestis.QuantumFieldTheory

open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler Spacetime

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} (hwa : N.IsWeaklyAdditive)
    (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H))
    (hU : ∀ (L : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier),
      U L (π a Ω) = π (N.action L a) Ω)
    (hpos : ∀ γ : ℝ → InhomogeneousLorentzGroup,
      IsOneParameterSubgroup γ → IsFutureTimelikeTranslation γ →
        IsPositiveEnergy (fun t => U (γ t)))
    (hcyc : GNS.IsCyclicVector π Ω)
    {B C : Set StandardMinkowskiSpacetime.Carrier} (hB : IsAlexandrovBasisSet B)
    (hne : B.Nonempty) (hC : IsAlexandrovBasisSet C)
    (hs : Spacetime.IsCompletelySpacelike StandardMinkowskiSpacetime
      standardMinkowskiTimeOrientation B C) :
    (0 : H →L[ℂ] H) = 0 :=
  reeh_schlieder_vacuum_separating hwa π Ω U hU hpos hcyc hB hne hC hs
    (by exact Subalgebra.zero_mem _) (by simp)
