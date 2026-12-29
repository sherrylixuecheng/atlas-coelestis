import Coelestis.ParticlePhysics.MuonDalitzEnergyWindow

/-!
# PP-17 · Equal selected energies and the integrated energy window

The equal-energy angular integral has an integrable endpoint even though
the recoil vanishes there. At unit coupling and parent mass two the
shrinking window gives the expected nonzero Fermi width.
-/

set_option autoImplicit false

open Coelestis.ParticlePhysics MeasureTheory Set Filter
open scoped Topology

example :
    (∫ c in Ioo (-1 : ℝ) 1, muonAngularWeight 2 1 1 c) =
      1 / (16 * Real.pi ^ 3) := by
  have h := muon_angular_energy_pushforward 2 1 1 one_pos one_pos (fun _ => 1)
  norm_num [setIntegral_const, Real.volume_real_Ioo] at h
  rw [h]
  ring

example :
    Tendsto (muonEnergyWindowWidth 1 2) (𝓝[>] 0)
      (𝓝 (1 / (6 * Real.pi ^ 3))) := by
  have h := muon_energy_window_width_tendsto 1 2 (by norm_num)
  convert h using 2
  norm_num
  ring
