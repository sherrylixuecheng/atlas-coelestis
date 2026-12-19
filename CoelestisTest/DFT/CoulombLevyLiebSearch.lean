import Coelestis.DFT.CoulombLevyLiebSearch

/-! # The zero external field pairs with every admissible H¹ density. -/
namespace CoelestisTest.DFT

open Coelestis.DFT DFT.Continuum.Coulomb QM.Schrodinger.Kato MeasureTheory

private def zeroField (N : ℕ) : MolecularFormPotential N :=
  ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

example (N : ℕ) :
    molecularFormEnergy (zeroField N) =
      ⨅ ρ : {ρ : R3 →₁[volume] ℝ // ∃ u : MolecularFormTrial N, u.density =ᵐ[volume] ⇑ρ},
        pureStateLevyLieb N ρ.val := by
  simpa [zeroField] using molecular_energy_levy_search (zeroField N)

end CoelestisTest.DFT
