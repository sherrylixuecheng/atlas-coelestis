import Coelestis.QuantumFieldTheory.ReehSchliederVacuumSeparating

/-!
# Tests for QF-62

Partial witness. The net is the concrete trivial Haag–Kastler net (every region ↦ `ℂ`),
the Hilbert space is `ℂ`, the vacuum is `1` and the Poincaré representation is trivial; the
positive-energy hypothesis is discharged. Still abstract: the representation `π` of the
choice-defined quasilocal algebra, weak additivity, cyclicity, and the spacelike pair of
diamonds. Discharging them needs an explicit description of `trivialHaagKastlerNet.quasilocal`
(built with `Classical.choice`) and two coordinate diamonds.
-/

open Coelestis.QuantumFieldTheory

open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler Spacetime

/-- Known answer: every local algebra of the trivial Haag–Kastler net is `ℂ`. -/
example (B : Set StandardMinkowskiSpacetime.Carrier) : trivialHaagKastlerNet.algebra B = ℂ :=
  rfl

/-- Known answer: the identity representation of `ℂ` on `ℂ` has cyclic vector `1`. -/
example : GNS.IsCyclicVector (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)) (1 : ℂ) := by
  have hRange : (Set.range fun a : ℂ => StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ) a 1) = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨z, by simp [Algebra.algebraMap_eq_smul_one]⟩
  unfold GNS.IsCyclicVector
  rw [hRange]
  exact dense_univ

/-- The positive-energy hypothesis holds for the trivial representation on `ℂ`. -/
private theorem trivial_positive_energy :
    ∀ γ : ℝ → InhomogeneousLorentzGroup,
      IsOneParameterSubgroup γ → IsFutureTimelikeTranslation γ →
        IsPositiveEnergy (fun t =>
          (fun _ : InhomogeneousLorentzGroup => LinearIsometryEquiv.refl ℂ ℂ) (γ t)) :=
  fun _ _ _ => isPositiveEnergy_const_refl

/-- QF-62 applied to the trivial net on `ℂ` with vacuum `1` and the trivial Poincaré
representation, with the positive-energy hypothesis discharged. -/
example (hwa : trivialHaagKastlerNet.IsWeaklyAdditive)
    (π : trivialHaagKastlerNet.quasilocal.carrier →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ))
    (hU : ∀ (L : InhomogeneousLorentzGroup) (a : trivialHaagKastlerNet.quasilocal.carrier),
      LinearIsometryEquiv.refl ℂ ℂ (π a 1) = π (trivialHaagKastlerNet.action L a) 1)
    (hcyc : GNS.IsCyclicVector π (1 : ℂ))
    {B C : Set StandardMinkowskiSpacetime.Carrier} (hB : IsAlexandrovBasisSet B)
    (hne : B.Nonempty) (hC : IsAlexandrovBasisSet C)
    (hs : Spacetime.IsCompletelySpacelike StandardMinkowskiSpacetime
      standardMinkowskiTimeOrientation B C)
    {R : ℂ →L[ℂ] ℂ} (hR : R ∈ trivialHaagKastlerNet.localVonNeumannAlgebra π hC)
    (hRΩ : R 1 = 0) :
    R = 0 :=
  reeh_schlieder_vacuum_separating hwa π 1 (fun _ => LinearIsometryEquiv.refl ℂ ℂ) hU
    trivial_positive_energy hcyc hB hne hC hs hR hRΩ
