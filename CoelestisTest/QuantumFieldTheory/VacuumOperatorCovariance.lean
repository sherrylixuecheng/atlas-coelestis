import Coelestis.QuantumFieldTheory.VacuumOperatorCovariance
import CoelestisTest.QuantumFieldTheory.ScalarNetFixture

/-! QF-63 · Tests for `vacuum_full_operator_covariance`.

Witness: the trivial Haag–Kastler net represented on `ℂ` (`ScalarNetFixture`), vacuum `1`
and the trivial Poincaré representation. Every element of the quasilocal algebra is a scalar
`z • 1`, so the covariance action is trivial, the vacuum implementation holds, and `1` is
cyclic. The theorem is then applied at the vector `ψ = 3`. Known answer: `π(2 • 1) 3 = 6`. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory.VacuumOperatorCovariance

open Coelestis.QuantumFieldTheory
open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler
open CoelestisTest.QuantumFieldTheory.ScalarNetFixture

/-- Every element of the trivial net's quasilocal algebra is a scalar multiple of `1`. -/
private theorem carrier_smul_one (a : trivialHaagKastlerNet.quasilocal.carrier) :
    ∃ z : ℂ, a = z • (1 : trivialHaagKastlerNet.quasilocal.carrier) := by
  let Q := trivialHaagKastlerNet.quasilocal
  let embed : ℂ →⋆ₐ[ℂ] Q.carrier := Q.ι isAlexandrovBasisSet_trivialBasisSet
  have hImage {D : Set StandardMinkowskiSpacetime.Carrier} (hD : IsAlexandrovBasisSet D)
      (z : ℂ) : Q.ι hD z = embed z := by
    let localEmbed : ℂ →⋆ₐ[ℂ] Q.carrier := Q.ι hD
    change localEmbed z = embed z
    calc
      localEmbed z = z • (1 : Q.carrier) := by
        simpa only [smul_eq_mul, mul_one, map_one] using map_smul localEmbed z (1 : ℂ)
      _ = embed z := by
        simpa only [smul_eq_mul, mul_one, map_one] using (map_smul embed z (1 : ℂ)).symm
  have hDense : Dense (Set.range embed) := Q.dense_range.mono (by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨D, hD, z, rfl⟩
    exact ⟨z, (hImage hD z).symm⟩)
  have hIso : Isometry embed := Q.isometry_ι isAlexandrovBasisSet_trivialBasisSet
  have hClosed : IsClosed (Set.range embed) := hIso.isClosedEmbedding.isClosed_range
  have hSurj : Function.Surjective embed := by
    intro x
    change x ∈ Set.range embed
    rw [← hClosed.closure_eq]
    exact hDense x
  obtain ⟨z, hz⟩ := hSurj a
  refine ⟨z, ?_⟩
  rw [← hz]
  simpa only [smul_eq_mul, mul_one, map_one] using map_smul embed z (1 : ℂ)

/-- The covariance action of the trivial net is trivial. -/
private theorem action_trivial (L : InhomogeneousLorentzGroup)
    (a : trivialHaagKastlerNet.quasilocal.carrier) : trivialHaagKastlerNet.action L a = a := by
  obtain ⟨z, rfl⟩ := carrier_smul_one a
  rw [map_smul, map_one]

private theorem scalar_smul_one (z : ℂ) :
    scalarRepresentation (z • (1 : trivialHaagKastlerNet.quasilocal.carrier)) 1 = z := by
  rw [map_smul, map_one scalarRepresentation]
  simp

private theorem scalar_cyclic : GNS.IsCyclicVector scalarRepresentation (1 : ℂ) := by
  have hRange : (Set.range fun a => scalarRepresentation a (1 : ℂ)) = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨z • 1, scalar_smul_one z⟩
  unfold GNS.IsCyclicVector
  rw [hRange]
  exact dense_univ

-- Every hypothesis discharged; covariance at the vector `ψ = 3`.
example (L : InhomogeneousLorentzGroup) (a : trivialHaagKastlerNet.quasilocal.carrier) :
    LinearIsometryEquiv.refl ℂ ℂ (scalarRepresentation a 3) =
      scalarRepresentation (trivialHaagKastlerNet.action L a)
        (LinearIsometryEquiv.refl ℂ ℂ 3) :=
  vacuum_full_operator_covariance scalarRepresentation 1
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) scalar_cyclic
    (fun L a => by rw [action_trivial]; rfl) L a 3

-- Known answer: the scalar `2 • 1` acts on `3` as multiplication by `2`.
example : scalarRepresentation ((2 : ℂ) • (1 : trivialHaagKastlerNet.quasilocal.carrier)) 3 =
    6 := by
  rw [map_smul, map_one]
  norm_num

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} (π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H))
    (hCyc : GNS.IsCyclicVector π Ω)
    (hU : ∀ (L : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier),
      U L (π a Ω) = π (N.action L a) Ω)
    (L : InhomogeneousLorentzGroup) (a b : N.quasilocal.carrier) :
    U L (π a (π b Ω)) = π (N.action L a) (π (N.action L b) Ω) := by
  rw [vacuum_full_operator_covariance π Ω U hCyc hU L a (π b Ω), hU L b]

end CoelestisTest.QuantumFieldTheory.VacuumOperatorCovariance
