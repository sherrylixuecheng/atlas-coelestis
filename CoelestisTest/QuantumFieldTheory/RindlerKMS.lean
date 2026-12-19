import Coelestis.QuantumFieldTheory.RindlerKMS

/-! The one-dimensional scalar net realizes the geometric modular hypothesis.
Its proper-time flow is the identity, including at acceleration `2π`, where
the rescaled strip is the unit strip. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory

open Hilbert6 Coelestis.QuantumFieldTheory Hilbert6.AQFT Hilbert6.AQFT.HaagKastler
  Hilbert6.GNS Hilbert6.Modular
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

set_option maxHeartbeats 800000 in
example :
    let M := trivialHaagKastlerNet.regionVonNeumann scalarRepresentation rightWedge
    IsKMSState (fun _ => StarAlgEquiv.refl ℂ (modularAlgebra M)) 1
      (vectorState (modularAlgebra M) (1 : ℂ) (by simp)) := by
  let hM := (trivialHaagKastlerNet.regionVonNeumann_isVonNeumannSet
    scalarRepresentation rightWedge).2
  have hC (z : ℂ) : scalarConjugation (scalarConjugation z) = z :=
    Complex.conj_conj z
  let U : InhomogeneousLorentzGroup →* (ℂ ≃ₗᵢ[ℂ] ℂ) := 1
  have hBoost (t : ℝ) :
      modularUnitaryGroup hM one_is_cyclic_separating scalarConjugation hC t =
        U (wedgeBoost (-(2 * Real.pi * t))) := by
    ext z
    have hZ : z = z • (1 : ℂ) := by simp
    nth_rw 1 [hZ]
    rw [map_smul, modularUnitaryGroup_apply_self]
    simp [U]
  obtain ⟨α, _, hAction, hKMS⟩ := rightWedge_kms_of_modular_boost U one_is_cyclic_separating
    scalarConjugation hC (by simp) (2 * Real.pi) (by positivity) hBoost
  have hFlow : α = fun _ => StarAlgEquiv.refl ℂ _ := by
    funext t
    apply StarAlgEquiv.ext
    intro x
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    simpa [U] using hAction t x z
  have hWidth : 2 * Real.pi / (2 * Real.pi) = 1 := div_self (by positivity)
  simpa only [hFlow, hWidth] using hKMS

end CoelestisTest.QuantumFieldTheory
