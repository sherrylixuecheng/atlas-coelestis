import Coelestis.QuantumInformation.JensenConverse

open Coelestis.QuantumInformation

open LownerHeinzTheorem JensenOperatorInequality

example {f : ℝ → ℝ} (h : CondV (ℋ := ℂ) f) :
    OperatorConvexOn (ℋ := ℂ) (Set.Ici (0 : ℝ)) f :=
  jensen_two_operator_implies_convexOn h
