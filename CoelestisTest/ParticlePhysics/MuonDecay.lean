import Coelestis.ParticlePhysics.MuonDecay
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # PP-17 · Known values for the massless Fermi width and electron spectrum -/

namespace Coelestis.ParticlePhysics

-- Unit mass and coupling give a nonzero width.
example : 0 < muonDecayWidth (muonDalitzDensity 1 1) := by
  rw [muon_fermi_width 1 1 _ (by norm_num) rfl]
  positivity

-- At the midpoint of the physical energy range the spectrum equals the total width.
example : muonElectronSpectrum (muonDalitzDensity 1 1) (1 / 2) = 1 / (192 * Real.pi ^ 3) := by
  rw [muon_michel_spectrum 1 1 (1 / 2) _ (by norm_num) rfl]
  norm_num
  ring

-- The Dalitz slice collapses at zero electron energy.
example : muonElectronSpectrum (muonDalitzDensity 1 1) 0 = 0 := by
  simp [muonElectronSpectrum, intervalIntegral.integral_same]

end Coelestis.ParticlePhysics
