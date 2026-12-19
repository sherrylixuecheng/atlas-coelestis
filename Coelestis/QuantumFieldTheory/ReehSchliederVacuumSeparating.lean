import Hilbert6.AQFT.HaagKastler.ReehSchlieder.Additivity

/-!
# QF-62 · Reeh–Schlieder separation from the global cyclic vacuum hypotheses

The imported weak-additivity vacuum result gives cyclicity in a nonempty
diamond from global cyclicity and positive energy. Combining this with
local von Neumann commutation across a spacelike pair gives separation
for the other diamond under those same global hypotheses. This avoids
postulating cyclicity separately for every translation-generated algebra.
-/

namespace Coelestis.QuantumFieldTheory

open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler Spacetime
open scoped InnerProductSpace

/-- A globally cyclic weakly additive vacuum separates the other local algebra in a spacelike pair. -/
theorem reeh_schlieder_vacuum_separating {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : HaagKastlerNet} (hwa : N.IsWeaklyAdditive)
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
      standardMinkowskiTimeOrientation B C)
    {R : H →L[ℂ] H} (hR : R ∈ N.localVonNeumannAlgebra π hC) (hRΩ : R Ω = 0) :
    R = 0 := by
  exact N.localVonNeumannAlgebra_separating π hB hC hs
    (reeh_schlieder_cyclic_of_vacuum hwa π Ω U hU hpos hcyc hB hne) hR hRΩ

end Coelestis.QuantumFieldTheory
