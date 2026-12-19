import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Massless tree-level muon decay on the reduced Dalitz triangle (PP-19)

Take an unpolarized muon at rest with mass `m > 0`, the tree-level V−A Fermi
contact interaction in natural units, and massless final leptons. Write
x for twice the electron energy divided by m, and y for the same ratio
for the electron antineutrino. The reduced phase space is the
triangle `0 ≤ x ≤ 1`, `1 - x ≤ y ≤ 1`.

The physical inputs are the spin-averaged squared amplitude
`16 G_F^2 m^4 y(1-y)`, the reduced measure `m^2/(128 π^3) dx dy`
and the rest-frame factor `1/(2m)`. Polynomial interval integration
gives first the electron Michel spectrum and then the total width. The
reduction from the invariant three-body measure and the derivation of the
spin sum from the interaction are assumed. Lepton masses, the finite W
propagator and radiative corrections lie outside this setting.

For the spectrum normalization see the
[PDG muon decay review](https://pdg.lbl.gov/2023/reviews/rpp2023-rev-muon-decay-params.pdf).
-/

namespace Coelestis.ParticlePhysics

/-- Width density with respect to the two reduced energies inside the Dalitz triangle. -/
noncomputable def muonDalitzDensity (gF mass y : ℝ) : ℝ :=
  (1 / (2 * mass)) * (16 * gF ^ 2 * mass ^ 4 * (y * (1 - y))) *
    (mass ^ 2 / (128 * Real.pi ^ 3))

/-- Electron-energy marginal for `0 ≤ x ≤ 1`, with signed interval
integration giving a polynomial extension outside that interval. -/
noncomputable def muonElectronSpectrum (density : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (1 - x)..1, density y

/-- Total width obtained by integrating over all allowed reduced electron energies. -/
noncomputable def muonDecayWidth (density : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, muonElectronSpectrum density x

/-- Integrating the given Dalitz density over the antineutrino energy gives
the unpolarized Michel spectrum in the massless limit. -/
theorem muon_michel_spectrum (gF mass x : ℝ) (density : ℝ → ℝ) (hMass : 0 < mass)
    (hDalitz : density = muonDalitzDensity gF mass) :
    muonElectronSpectrum density x =
      (gF ^ 2 * mass ^ 5 / (96 * Real.pi ^ 3)) * (x ^ 2 * (3 - 2 * x)) := by
  sorry

/-- In the given massless tree-level model, the integrated width scales
quadratically with `G_F` and as the fifth power of the muon mass. -/
theorem muon_fermi_width (gF mass : ℝ) (density : ℝ → ℝ) (hMass : 0 < mass)
    (hDalitz : density = muonDalitzDensity gF mass) :
    muonDecayWidth density = gF ^ 2 * mass ^ 5 / (192 * Real.pi ^ 3) := by
  sorry

end Coelestis.ParticlePhysics
