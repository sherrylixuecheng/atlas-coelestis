import Coelestis.QuantumInformation.StabilizerSampling

/-! QI-25 · Exact code-level witnesses for signed outcomes and measurement back-action. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

example : GkBranch ([] : List (GkGate 1)) [] 1 1 := by
  simpa [gkCircuitMat] using gkBranch_start ([] : List (GkGate 1))

-- The sign of -Z on |0⟩ is fixed even if the supplied bit is false.
example : (gkSample (n := 1) [] [] (true, fun _ => 3) false).1 = true := by decide

-- A repeated Y measurement must agree even when the second coin differs.
example : (gkRun (n := 1) [] [] [((false, fun _ => 2), true),
    ((false, fun _ => 2), false)]).1 = [true, true] := by decide

-- X, Z, X on |0⟩: the intervening Z destroys the first X constraint.
example : (gkRun (n := 1) [] [] [((false, fun _ => 1), true),
    ((false, fun _ => 3), true), ((false, fun _ => 1), false)]).1 =
    [true, true, false] := by decide

-- S H |0⟩ is a +Y eigenstate. This also checks the inverse order and S†.
example : (gkSample (n := 1) (gkDecoder [.h 0, .s 0]) []
    (false, fun _ => 2) true).1 = false := by decide

-- Both computational outcomes are correlated on a Bell pair.
example (b : Bool) :
    (gkRun (n := 2) (gkDecoder [.h 0, .cnot 0 1 (by decide)]) []
      [((false, ![3, 0]), b), ((false, ![0, 3]), !b)]).1 = [b, b] := by
  cases b <;> decide

end Coelestis.QuantumInformation
