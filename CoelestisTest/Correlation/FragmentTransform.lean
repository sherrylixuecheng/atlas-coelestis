import Coelestis.Correlation.FragmentTransform

/-! # Independent scalar fragment Hamiltonians with nonzero cluster amplitudes. -/
namespace CoelestisTest.Correlation

open Coelestis.Correlation FQChem.VariationalMethods Matrix

example (HA HB TA TB : Matrix Unit Unit ℂ) :
    transformed (HA + HB) (TA + TB) = transformed HA TA + transformed HB TB := by
  have hc (A B : Matrix Unit Unit ℂ) : Commute A B := by
    show A * B = B * A
    ext i j
    cases i
    cases j
    simp [Matrix.mul_apply, mul_comm]
  exact cc_fragment_additivity HA HB TA TB (hc TA TB) (hc HA TB) (hc HB TA)

example (H : Matrix Unit Unit ℂ) : transformed H 0 = H := by simp [transformed]

end CoelestisTest.Correlation
