import Coelestis.DFT.CoulombLevyLiebSearch

/-! # DF-28 tests

* The hydrogen-like field (one electron, one unit nucleus at the origin) is a concrete external
  field whose density pairing is supplied by `nuclearFormField`; the Levy search is applied to it
  and cross-checked against the spectral ground energy via `molecularFormEnergy_nuclear`.
* Known answer: the field is `-1/|r|`.
* The zero-field instance is kept. -/
namespace CoelestisTest.DFT

open Coelestis.DFT DFT.Continuum.Coulomb QM.Schrodinger.Kato MeasureTheory

private def zeroField (N : ℕ) : MolecularFormPotential N :=
  ⟨fun _ ↦ 0, fun _ ↦ by simp⟩

example (N : ℕ) :
    molecularFormEnergy (zeroField N) =
      ⨅ ρ : {ρ : R3 →₁[volume] ℝ // ∃ u : MolecularFormTrial N, u.density =ᵐ[volume] ⇑ρ},
        pureStateLevyLieb N ρ.val := by
  simpa [zeroField] using molecular_energy_levy_search (zeroField N)

/-- One unit nucleus at the origin. -/
private noncomputable def hydrogen : MolecularFormPotential 1 :=
  nuclearFormField 1 (![0] : Fin 1 → R3) ![1]

/-- Headline theorem (DF-28) for the hydrogen-like field. -/
example :
    molecularFormEnergy hydrogen =
      ⨅ ρ : {ρ : R3 →₁[volume] ℝ // ∃ u : MolecularFormTrial 1, u.density =ᵐ[volume] ⇑ρ},
        pureStateLevyLieb 1 ρ.val + ((∫ r, hydrogen.val r * ρ.val r : ℝ) : EReal) :=
  molecular_energy_levy_search hydrogen

/-- Cross-check: the Levy search reproduces the spectral fermionic ground energy. -/
example :
    (QM.Schrodinger.HVZ.fermionicEnergy (![0] : Fin 1 → R3) ![1] 1 : EReal) =
      ⨅ ρ : {ρ : R3 →₁[volume] ℝ // ∃ u : MolecularFormTrial 1, u.density =ᵐ[volume] ⇑ρ},
        pureStateLevyLieb 1 ρ.val + ((∫ r, hydrogen.val r * ρ.val r : ℝ) : EReal) := by
  rw [← molecularFormEnergy_nuclear]
  exact molecular_energy_levy_search hydrogen

/-- Known answer: the hydrogen-like field is `-1/|r|`. -/
example (r : R3) : hydrogen.val r = -1 / ‖r‖ := by
  simp [hydrogen, nuclearFormField, nuclearPotential]

end CoelestisTest.DFT
