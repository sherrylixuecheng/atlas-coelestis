import Coelestis.QuantumFieldTheory.BisognanoWichmannExact
import CoelestisTest.QuantumFieldTheory.ScalarNetFixture

/-! Tests for QF-140 in the scalar model: the trivial Haag–Kastler net represented on `ℂ` with
vacuum `1`. Every operator on `ℂ` is a scalar, so every region algebra is all of `B(ℂ)`. The
geometric-conjugation hypothesis of the wedge-duality theorem holds, and the theorem returns the
known answer `R(W_L) = R(W_R)' = B(ℂ)`. The no-internal-flow hypothesis also holds there, because
a unitary on `ℂ` fixing `1` is the identity. A full covariant vacuum representation of this model
is not constructed here. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory.BisognanoWichmannExact

open Hilbert6 Coelestis.QuantumFieldTheory Hilbert6.AQFT Hilbert6.AQFT.HaagKastler
  Hilbert6.GNS Hilbert6.Modular
open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)
open CoelestisTest.QuantumFieldTheory.ScalarNetFixture
open scoped ComplexConjugate

private theorem scalarConjugation_involutive (z : ℂ) :
    scalarConjugation (scalarConjugation z) = z :=
  Complex.conj_conj z

/-- Bounded operators on `ℂ` commute. -/
private theorem scalar_mul_comm (S T : ℂ →L[ℂ] ℂ) : S * T = T * S := by
  have hScalar : ∀ (A : ℂ →L[ℂ] ℂ) (w : ℂ), A w = w * A 1 := fun A w => by
    simpa using map_smul A w (1 : ℂ)
  apply ContinuousLinearMap.ext
  intro z
  change S (T z) = T (S z)
  rw [hScalar S (T z), hScalar T z, hScalar T (S z), hScalar S z]
  ring

private theorem scalar_centralizer (S : Set (ℂ →L[ℂ] ℂ)) : Set.centralizer S = Set.univ :=
  Set.eq_univ_of_forall fun T => Set.mem_centralizer_iff.mpr fun m _ => scalar_mul_comm m T

/-- Known answer: every region algebra of the scalar model is `B(ℂ)`. -/
private theorem scalar_region (O : Set StandardMinkowskiSpacetime.Carrier) :
    trivialHaagKastlerNet.regionVonNeumann scalarRepresentation O = Set.univ := by
  show Set.centralizer (Set.centralizer _) = Set.univ
  exact scalar_centralizer _

/-- The wedge-duality hypotheses hold together in the scalar model, and the theorem gives
`R(W_L) = R(W_R)'`, which is `B(ℂ)`. -/
example :
    trivialHaagKastlerNet.regionVonNeumann scalarRepresentation leftWedge =
        Set.centralizer (trivialHaagKastlerNet.regionVonNeumann scalarRepresentation rightWedge) ∧
      Set.centralizer (trivialHaagKastlerNet.regionVonNeumann scalarRepresentation rightWedge) =
        Set.univ := by
  refine ⟨(wedgeDuality_of_modularConjugation_subset one_is_cyclic_separating scalarConjugation
    scalarConjugation_involutive ?_).1, scalar_centralizer _⟩
  rw [scalar_region leftWedge]
  exact Set.subset_univ _

/-- The no-internal-flow hypothesis holds in the scalar model with trivial `U`: an internal
symmetry fixes the vacuum `1`, hence is the identity on `ℂ`. -/
example :
    ∀ X : ℝ → (ℂ ≃ₗᵢ[ℂ] ℂ), IsOneParameterUnitaryGroup X → IsStronglyContinuous X →
      (∀ t, trivialHaagKastlerNet.IsInternalSymmetry scalarRepresentation (1 : ℂ) (X t)) →
      (∀ (t : ℝ) (a : SpacetimeModel) (ψ : ℂ),
        X t ((fun _ : InhomogeneousLorentzGroup => LinearIsometryEquiv.refl ℂ ℂ)
            (translationSub a) ψ) =
          (fun _ : InhomogeneousLorentzGroup => LinearIsometryEquiv.refl ℂ ℂ)
            (translationSub a) (X t ψ)) →
      (∀ (t s : ℝ) (ψ : ℂ),
        X t ((fun _ : InhomogeneousLorentzGroup => LinearIsometryEquiv.refl ℂ ℂ)
            (wedgeBoost s) ψ) =
          (fun _ : InhomogeneousLorentzGroup => LinearIsometryEquiv.refl ℂ ℂ)
            (wedgeBoost s) (X t ψ)) →
      ∀ t, X t = LinearIsometryEquiv.refl ℂ ℂ := by
  intro X _ _ hInt _ _ t
  refine LinearIsometryEquiv.ext fun z => ?_
  have hOne : X t 1 = 1 := (hInt t).apply_vacuum
  have hz : X t z = z * X t 1 := by simpa using map_smul (X t) z (1 : ℂ)
  have hId : X t z = z := by rw [hz, hOne, mul_one]
  exact hId

end CoelestisTest.QuantumFieldTheory.BisognanoWichmannExact
