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

/-- The H¹ molecular energy is the infimum of the Levy–Lieb functional
plus the external pairing over represented L¹ densities. -/
theorem molecular_energy_levy_search {N : ℕ} (v : MolecularFormPotential N) :
    molecularFormEnergy v =
      ⨅ ρ : {ρ : R3 →₁[volume] ℝ // ∃ u : MolecularFormTrial N, u.density =ᵐ[volume] ⇑ρ},
        pureStateLevyLieb N ρ.val + ((∫ r, v.val r * ρ.val r : ℝ) : EReal) := by
  sorry

end Coelestis.DFT
