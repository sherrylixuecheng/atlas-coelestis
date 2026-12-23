import Coelestis.QuantumFieldTheory.CasimirTransverseSpectrum

/-!
# QF-137 · Tests for the transverse Casimir spectrum

* Witness: with `ℏ = c = A = a = 1` (the only hypothesis is `0 < a`) the regulated relative energy
  tends to `-π²/720`.
* Known answers for the single-index radial integral `∫_{Δs}^∞ ω² e^{-εω} dω`:
  at `ε = Δ = 1`, `s = 0` it is `Γ(3) = 2`, and at `s = 1` it is `e^{-1}(1 + 2 + 2) = 5/e`.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example :
    Tendsto (plateTransverseRelativeEnergy 1 1 1 1) (𝓝[>] (0 : ℝ))
      (𝓝 (-Real.pi^2 / 720)) := by
  simpa using plate_transverse_regulator_limit 1 1 1 1 (by norm_num)

/-- Known answer: `∫₀^∞ ω² e^{-ω} dω = 2`. -/
example : plateTransverseEnergy 1 1 0 = 2 := by
  rw [plate_transverse_energy_weight 1 1 0 one_pos one_pos le_rfl]
  norm_num [plateCutoffWeight]

/-- Known answer: `∫₁^∞ ω² e^{-ω} dω = 5 e^{-1}`. -/
example : plateTransverseEnergy 1 1 1 = 5 * Real.exp (-1) := by
  rw [plate_transverse_energy_weight 1 1 1 one_pos one_pos zero_le_one]
  simp only [plateCutoffWeight]
  ring_nf

end Coelestis.QuantumFieldTheory
