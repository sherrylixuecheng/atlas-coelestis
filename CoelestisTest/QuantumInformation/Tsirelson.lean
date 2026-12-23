import Coelestis.QuantumInformation.Tsirelson

/-!
# QI-11.2–11.4 · Quantum witnesses and CHSH optimality

On a pair of one-dimensional systems, Alice always returns `true` and Bob
always returns `false`. The deterministic POVMs realize a normalized quantum
behavior with CHSH value −2. The PR-box check tests an anticorrelated outcome
at the settings pair (1, 1). Known answers for Alice's axes: setting 0 is Pauli Z and
setting 1 is Pauli X, checked entrywise, and both square to the identity.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QIT QIT.Bell
open scoped ComplexOrder MatrixOrder

private noncomputable def certainOutcome {Outcome Basis : Type}
    [Fintype Outcome] [DecidableEq Outcome] [Fintype Basis] [DecidableEq Basis]
    (chosen : Outcome) : POVM Outcome Basis where
  effects outcome := if outcome = chosen then 1 else 0
  pos outcome := by
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  sum_eq_one := by simp

private noncomputable def constantRealization :
    QuantumRealization (Fin 2) (Fin 2) Bool Bool where
  HA := PUnit
  HB := PUnit
  rho := State.unit.prod State.unit
  alice _ := certainOutcome true
  bob _ := certainOutcome false
  joint _ _ := certainOutcome (true, false)
  joint_effects _ _ outcome := by
    obtain ⟨a, b⟩ := outcome
    cases a <;> cases b <;> simp [certainOutcome]

example : ∃ p : CHSHBehavior, IsQuantum p ∧ CHSH.value p = -2 := by
  refine ⟨deterministicBehavior ((fun _ => true), (fun _ => false)), ?_, ?_⟩
  · refine ⟨constantRealization, ?_⟩
    intro a b x y
    apply NNReal.eq
    change _ = ((certainOutcome (true, false)).prob (State.unit.prod State.unit) (a, b) : ℝ)
    rw [POVM.prob_eq_trace_re]
    cases a <;> cases b <;>
      simp [deterministicBehavior, certainOutcome, State.trace_eq_one]
  · norm_num [CHSH.value_eq_correlators, CHSH.correlator_deterministicBehavior,
      CHSH.outcomeSign]

example : CHSH.prBox.prob true false 1 1 = 1 / 2 := by
  rfl

-- The witness and the upper bound use the same set of quantum behaviors.
example : IsGreatest {s : ℝ | ∃ p : CHSHBehavior, IsQuantum p ∧ CHSH.value p = s}
    (2 * Real.sqrt 2) := by
  refine ⟨tsirelson_attained, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans (chsh_abs_le_two_mul_sqrt_two p hp)

-- The attained value is strictly outside the local interval.
example : ∃ p : CHSHBehavior, IsQuantum p ∧ ¬ IsLocal p := by
  obtain ⟨p, hq, hs⟩ := tsirelson_attained
  refine ⟨p, hq, fun hl => ?_⟩
  have h := CHSH.value_le_two_of_isLocal p hl
  have hroot : 1 < Real.sqrt 2 := by
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

section AliceAxes

open Singlet.Witness

/-- Known answer: `aliceAxis 0 = σ_z` has `⟨1|σ_z|1⟩ = -1`, and `aliceAxis 1 = σ_x` has
`⟨0|σ_x|1⟩ = 1`. -/
example : aliceAxis 0 true true = -1 ∧ aliceAxis 0 false true = 0 ∧
    aliceAxis 1 false true = 1 ∧ aliceAxis 1 true true = 0 := by
  simp [aliceAxis, QIT.TwoQubit.sigmaZ, QIT.TwoQubit.sigmaX]

/-- Both of Alice's observables square to the identity. -/
example : aliceAxis 0 * aliceAxis 0 = 1 ∧ aliceAxis 1 * aliceAxis 1 = 1 :=
  ⟨aliceAxis_square 0, aliceAxis_square 1⟩

end AliceAxes

end Coelestis.QuantumInformation
