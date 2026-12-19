import Coelestis.QuantumFieldTheory.BisognanoWichmannExact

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
open scoped ComplexConjugate

private noncomputable def scalarRepresentation :
    trivialHaagKastlerNet.quasilocal.carrier →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) := by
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
  exact (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp
    (StarAlgEquiv.ofBijective embed ⟨hIso.injective, hSurj⟩).symm.toStarAlgHom

private noncomputable def scalarConjugation : ℂ ≃ₗᵢ⋆[ℂ] ℂ where
  toFun := (starRingEnd ℂ)
  invFun := (starRingEnd ℂ)
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  map_add' := map_add _
  map_smul' := by intro c z; exact map_mul _ c z
  norm_map' := Complex.norm_conj

private theorem one_is_cyclic_separating :
    IsCyclicSeparatingVector
      (trivialHaagKastlerNet.regionVonNeumann scalarRepresentation rightWedge) (1 : ℂ) := by
  let M := trivialHaagKastlerNet.regionVonNeumann scalarRepresentation rightWedge
  have hM := (trivialHaagKastlerNet.regionVonNeumann_isVonNeumannSet
    scalarRepresentation rightWedge).2
  obtain ⟨_, _, ⟨A, hA⟩, ⟨B, hB⟩⟩ := isVonNeumannSet_centralizer hM
  change Dense ((fun T : ℂ →L[ℂ] ℂ => T 1) '' M) ∧
    Dense ((fun T : ℂ →L[ℂ] ℂ => T 1) '' Set.centralizer M)
  have denseScalar (S : StarSubalgebra ℂ (ℂ →L[ℂ] ℂ)) :
      Dense ((fun T : ℂ →L[ℂ] ℂ => T 1) '' (S : Set (ℂ →L[ℂ] ℂ))) := by
    intro z
    apply subset_closure
    refine ⟨z • (1 : ℂ →L[ℂ] ℂ), S.smul_mem (one_mem S) z, ?_⟩
    simp
  exact ⟨by simpa only [M, ← hA] using denseScalar A,
    by simpa only [M, ← hB] using denseScalar B⟩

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
