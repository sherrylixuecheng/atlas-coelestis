import Coelestis.QuantumFieldTheory.ScalarCCRModeLimit

open Coelestis.QuantumFieldTheory


open scoped ComplexConjugate

example : (1 : ℂ) * conj Complex.I - conj (1 : ℂ) * Complex.I = -2 * Complex.I := by
  simp
  <;> ring
