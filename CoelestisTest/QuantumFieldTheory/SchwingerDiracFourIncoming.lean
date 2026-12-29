import Coelestis.QuantumFieldTheory.SchwingerDiracFourIncoming

/-!
# QF-235 · Checks for four-spinor incoming solutions

A massive mode with nonzero transverse and canonical momenta witnesses all
the conditions. The massless zero-transverse-momentum occupation is one.
-/

set_option autoImplicit false

open Coelestis.QuantumFieldTheory Filter
open scoped Topology

example :
    ∃ ψ : ℝ → Fin 4 → ℂ, IsSchwingerDiracFourMode 3 5 1 2 2 ψ ∧
      schwingerDiracFourNormSq (ψ 0) = 1 ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight 1 2 2 (5 + 3 * t) (ψ t))
        atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight 1 2 2 (5 + 3 * t) (ψ t))
        atTop (𝓝 (Real.exp (-3 * Real.pi))) := by
  have hExponent : -Real.pi * ((1 : ℝ) ^ 2 + 2 ^ 2 + 2 ^ 2) / 3 = -3 * Real.pi := by
    ring
  simpa only [hExponent] using
    schwinger_dirac_four_exists_incoming 3 5 1 2 2 (by norm_num)

example :
    ∃ ψ : ℝ → Fin 4 → ℂ, IsSchwingerDiracFourMode 1 0 0 0 0 ψ ∧
      schwingerDiracFourNormSq (ψ 0) = 1 ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight 0 0 0 t (ψ t)) atBot (𝓝 0) ∧
      Tendsto (fun t => schwingerDiracFourPositiveWeight 0 0 0 t (ψ t)) atTop (𝓝 1) := by
  simpa using schwinger_dirac_four_exists_incoming 1 0 0 0 0 one_pos
