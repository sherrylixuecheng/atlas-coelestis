import Coelestis.VibrationRotation.FockSchrodingerRaising

/-!
# VR-19 · Tests for matching formal Fock and Schrödinger raising

* Non-vacuity: a concrete one-dimensional oscillator with unit mass and frequency; the
  theorem applies to its ground state, and the formal-Fock half gives the raised vacuum.
* Known answers: the vacuum ket has unit coefficient at the zero occupation, and the
  square-root coefficients are `√1 = 1` and `√4 = 2`.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open BosonicLean.Fock

/-- A one-dimensional oscillator with unit mass and unit frequency. -/
private noncomputable def unitOscillator1 : QuantumMechanics.HarmonicOscillator 1 :=
  ⟨1, one_pos, fun _ => 1, fun _ => one_pos⟩

/-- Non-vacuity: the theorem holds for the concrete oscillator and the vacuum. -/
example :=
  fock_schrodinger_raising_agree unitOscillator1 (0 : Fin 1) (0 : Fin 1 →₀ ℕ)

/-- Raising the formal vacuum gives coefficient `√1` times the one-quantum ket. -/
example : FormalFock.create (0 : Fin 1) (formalOscillatorKet (0 : Fin 1 →₀ ℕ)) =
    sqrtC 1 • formalOscillatorKet (Finsupp.single (0 : Fin 1) 1) := by
  obtain ⟨hFock, -⟩ := fock_schrodinger_raising_agree unitOscillator1 (0 : Fin 1) 0
  simpa using hFock

example : (formalOscillatorKet (0 : Fin 1 →₀ ℕ)).coeff 0 = 1 := by
  simp [formalOscillatorKet]

example : sqrtC 1 = 1 := by simp [sqrtC]

example : sqrtC 4 = 2 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp [sqrtC, h]

end Coelestis.VibrationRotation
