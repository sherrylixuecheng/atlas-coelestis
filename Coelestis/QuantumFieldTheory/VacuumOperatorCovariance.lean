import Hilbert6.AQFT.HaagKastler.VacuumState

/-!
# QF-63 · Full operator covariance from the cyclic vacuum implementation

The imported GNS covariance statement implements the spacetime action
on vectors π(a)Ω. This dense set is invariant under the representation,
so multiplicativity gives the intertwining identity there for every
observable. Continuity of the bounded operators extends that identity
to all Hilbert-space vectors.
-/

namespace Coelestis.QuantumFieldTheory

open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler

/-- GNS vacuum implementation implies covariance as an equality on the entire Hilbert space. -/
theorem vacuum_full_operator_covariance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : HaagKastlerNet}
    (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H))
    (hCyc : GNS.IsCyclicVector π Ω)
    (hU : ∀ (L : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier),
      U L (π a Ω) = π (N.action L a) Ω)
    (L : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier) (ψ : H) :
    U L (π a ψ) = π (N.action L a) (U L ψ) := by
  have hEq : (fun ψ => U L (π a ψ)) = fun ψ => π (N.action L a) (U L ψ) := by
    apply Continuous.ext_on hCyc ((U L).continuous.comp (π a).continuous)
      ((π (N.action L a)).continuous.comp (U L).continuous)
    rintro _ ⟨b, rfl⟩
    change U L ((π a * π b) Ω) = π (N.action L a) (U L (π b Ω))
    rw [← map_mul, hU, hU, map_mul, map_mul]
    rfl
  exact congrFun hEq ψ

end Coelestis.QuantumFieldTheory
