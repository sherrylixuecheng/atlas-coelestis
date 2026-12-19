import BosonicLean.Fock.Ladder
import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates
import Mathlib.Tactic

/-!
# Matching formal Fock and oscillator raising on occupation vectors (VR-19)

Compare a pure formal occupation vector with the normalized Schrödinger
eigenfunction carrying the same labels. Applying the two creation
operators gives the same updated labels and square-root coefficient.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open BosonicLean.Fock QuantumMechanics

/-- Pure formal occupation state, with unit coefficient at n and zero elsewhere. -/
noncomputable def formalOscillatorKet {d : ℕ} (n : Fin d →₀ ℕ) : FormalFock (Fin d) ℂ :=
  ⟨fun k => if k = n then 1 else 0⟩

/-- The two representations have identical raising actions on matching pure occupation states. -/
theorem fock_schrodinger_raising_agree {d : ℕ} (Q : HarmonicOscillator d)
    (i : Fin d) (n : Fin d →₀ ℕ) :
    let raised := n + Finsupp.single i 1
    let coefficient := BosonicLean.Fock.sqrtC (n i + 1)
    FormalFock.create i (formalOscillatorKet n) = coefficient • formalOscillatorKet raised ∧
    Q.raisingCLM i (Q.eigenfunction n) = coefficient • Q.eigenfunction raised := by
  sorry

end Coelestis.VibrationRotation
