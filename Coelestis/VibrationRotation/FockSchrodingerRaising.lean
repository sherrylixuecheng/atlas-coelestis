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
  dsimp only
  constructor
  · ext k
    rw [FormalFock.coeff_create]
    change (if 0 < k i then sqrtC (k i) •
      (if k - Finsupp.single i 1 = n then (1 : ℂ) else 0) else 0) =
      sqrtC (n i + 1) • (if k = n + Finsupp.single i 1 then (1 : ℂ) else 0)
    by_cases hk : k = n + Finsupp.single i 1
    · subst k
      simp [FormalFock.add_single_sub_single]
    · rw [ite_eq_right hk]
      by_cases hi : 0 < k i
      · have hSub : k - Finsupp.single i 1 ≠ n := by
          intro h
          apply hk
          rw [← h, FormalFock.sub_single_add_single hi]
        simp [hi, hSub]
      · simp [hi]
  · rw [Q.raising_eigenfunction]
    have hCoeff : ((Real.sqrt ((n i : ℝ) + 1) : ℝ) : ℂ) = sqrtC (n i + 1) := by
      simp [sqrtC]
    rw [hCoeff]
    congr 1
    apply congrArg Q.eigenfunction
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj, hj]

end Coelestis.VibrationRotation
