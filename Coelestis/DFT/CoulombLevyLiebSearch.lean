import DFT.Continuum.Coulomb.ConstrainedSearch
import DFT.Continuum.Coulomb.FixedDensityCompact

/-!
# DF-28 · Full H¹ molecular variational principle through density fibers

For external fields that pair integrably with every form-domain density,
the continuum spinless Coulomb energy can be searched first over L¹
densities represented by H¹ states and then over internal energies at
fixed density. The fixed-density minimizer from the imported constrained
search supplies the reverse inequality. No assertion is made about spin
or about existence of a global ground state.
-/
namespace Coelestis.DFT

open DFT.Continuum.Coulomb QM.Schrodinger.Kato MeasureTheory

set_option maxHeartbeats 350000 in
/-- The H¹ molecular energy is the infimum of the Levy–Lieb functional
plus the external pairing over represented L¹ densities. -/
theorem molecular_energy_levy_search {N : ℕ} (v : MolecularFormPotential N) :
    molecularFormEnergy v =
      ⨅ ρ : {ρ : R3 →₁[volume] ℝ // ∃ u : MolecularFormTrial N, u.density =ᵐ[volume] ⇑ρ},
        pureStateLevyLieb N ρ.val + ((∫ r, v.val r * ρ.val r : ℝ) : EReal) := by
  let TrialEnergy : MolecularFormTrial N → EReal :=
    fun u ↦ (u.internalEnergy + ∫ r, v.val r * u.density r : ℝ)
  apply le_antisymm
  · apply le_iInf
    intro ρ
    obtain ⟨u, hu, hMin⟩ := exists_fixedDensity_minimizer ρ.property
    let Fiber := {w : MolecularFormTrial N // w.density =ᵐ[volume] ⇑ρ.val}
    let fiberEnergy : Fiber → EReal := fun w ↦ (w.val.internalEnergy : EReal)
    let witness : Fiber := ⟨u, hu⟩
    have hLE := iInf_le fiberEnergy witness
    have hGE : (u.internalEnergy : EReal) ≤ ⨅ w : Fiber, fiberEnergy w := by
      apply le_iInf
      intro w
      exact EReal.coe_le_coe_iff.mpr (hMin.2 ⟨w.val, w.property, rfl⟩)
    have hLL : pureStateLevyLieb N ρ.val = (u.internalEnergy : EReal) :=
      le_antisymm hLE hGE
    have hPair : (∫ r, v.val r * u.density r) = ∫ r, v.val r * ρ.val r :=
      integral_congr_ae (hu.mono fun r hr ↦ congrArg (v.val r * ·) hr)
    calc
      molecularFormEnergy v ≤ ((u.internalEnergy + ∫ r, v.val r * u.density r : ℝ) : EReal) :=
        iInf_le TrialEnergy u
      _ = _ := by rw [EReal.coe_add, hLL, hPair]
  · unfold molecularFormEnergy
    apply le_iInf
    intro u
    let ρ := u.densityL1
    have hu : u.density =ᵐ[volume] ⇑ρ := u.coe_densityL1.symm
    have hLL : pureStateLevyLieb N ρ ≤ (u.internalEnergy : EReal) := by
      let Fiber := {w : MolecularFormTrial N // w.density =ᵐ[volume] ⇑ρ}
      let fiberEnergy : Fiber → EReal := fun w ↦ (w.val.internalEnergy : EReal)
      let witness : Fiber := ⟨u, hu⟩
      exact iInf_le fiberEnergy witness
    have hPair : (∫ r, v.val r * u.density r) = ∫ r, v.val r * ρ r :=
      integral_congr_ae (hu.mono fun r hr ↦ congrArg (v.val r * ·) hr)
    let Domain := {ρ : R3 →₁[volume] ℝ // ∃ u : MolecularFormTrial N, u.density =ᵐ[volume] ⇑ρ}
    let objective : Domain → EReal := fun z ↦
      pureStateLevyLieb N z.val + ((∫ r, v.val r * z.val r : ℝ) : EReal)
    refine (iInf_le objective ⟨ρ, u, hu⟩).trans ?_
    change pureStateLevyLieb N ρ + ((∫ r, v.val r * ρ r : ℝ) : EReal) ≤ _
    rw [EReal.coe_add, hPair]
    exact add_le_add_left hLL _

end Coelestis.DFT
