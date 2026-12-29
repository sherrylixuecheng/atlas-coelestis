import Coelestis.QuantumFieldTheory.SchwingerDiracScattering

/-!
# QF-130 · Checks for constant-field Dirac scattering

A mode of positive transverse mass and nonzero canonical momentum witnesses
the scattering hypotheses. At zero transverse mass, the incoming upper
component changes from negative to positive energy and the outgoing
probability is one.
-/

set_option autoImplicit false

open Coelestis.QuantumFieldTheory Filter
open scoped Topology

example :
    ∃ u v : ℝ → ℂ, IsSchwingerDiracMode 1 3 1 u v ∧
      Complex.normSq (u 0) + Complex.normSq (v 0) = 1 ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (3 + t) 1 (u t) (v t)) atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerPositiveEnergyWeight (3 + t) 1 (u t) (v t))
        atTop (𝓝 (Real.exp (-Real.pi))) := by
  obtain ⟨u, v, hMode, hNorm, hIn⟩ := schwinger_dirac_exists_incoming 1 3 1 one_pos
  have hOut := schwinger_dirac_scattering_occupation 1 3 1 one_pos u v hMode hNorm hIn
  exact ⟨u, v, hMode, hNorm, by simpa using hIn, by simpa using hOut⟩

example (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode 1 3 0 u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1)
    (hIn : Tendsto (fun t => schwingerPositiveEnergyWeight (3 + t) 0 (u t) (v t))
      atBot (𝓝 0)) :
    Tendsto (fun t => schwingerPositiveEnergyWeight (3 + t) 0 (u t) (v t))
      atTop (𝓝 1) := by
  simpa using schwinger_dirac_scattering_occupation 1 3 0 one_pos u v hMode hNorm
    (by simpa using hIn)

example :
    schwingerPositiveEnergyWeight (-1) 0 1 0 = 0 ∧
      schwingerPositiveEnergyWeight 1 0 1 0 = 1 := by
  norm_num [schwingerPositiveEnergyWeight]
