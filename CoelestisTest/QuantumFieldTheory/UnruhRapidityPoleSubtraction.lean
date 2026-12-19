import Coelestis.QuantumFieldTheory.UnruhRapidityPoleSubtraction

/-! QF-24 · The subtraction applies locally, and a regular point of the
original kernel has an explicit value. -/

open Filter Coelestis.QuantumFieldTheory
open scoped Topology

example : ∃ R : ℂ → ℂ, DifferentiableAt ℂ R 0 ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → unruhRapidityKernel z = 1 / z ^ 2 + R z := by
  obtain ⟨R, hR, hEq⟩ := unruh_rapidity_holomorphic_remainder
  exact ⟨R, hR.differentiableAt, hEq⟩

example : unruhRapidityKernel (Complex.log 2) = 2 := by
  rw [unruhRapidityKernel, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
  norm_num
