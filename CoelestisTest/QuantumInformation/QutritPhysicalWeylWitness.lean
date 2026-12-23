import Coelestis.QuantumInformation.QutritPhysicalWeylWitness

/-!
# Tests for the qutrit complex Weyl witness

The theorem `qutrit_complex_weyl_witness` has no hypotheses beyond the choice of a
nonidentity displacement; it is applied at the pure shift `(1, 0)` and the pure clock
`(0, 1)`. Known answers: the fiducial entries are `0, 5, -3 - 4i`, the last of squared
modulus `25`, and the clock phase is a unit complex number with real part `-1/2`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Through the theorem: the squared norm of the fiducial is `50`. -/
example : (∑ i : Fin 3, Complex.normSq (qutritComplexWitness i)) = 50 :=
  And.left qutrit_complex_weyl_witness

/-- Through the theorem at the shift `(1, 0)`. -/
example : Complex.normSq (qutritWeylOverlap 1 0 / 50) = 1 / 4 :=
  And.right qutrit_complex_weyl_witness 1 0 (Or.inl (by decide))

/-- Through the theorem at the clock `(0, 1)`. -/
example : Complex.normSq (qutritWeylOverlap 0 1 / 50) = 1 / 4 :=
  And.right qutrit_complex_weyl_witness 0 1 (Or.inr (by decide))

/-- Known answer: the middle fiducial entry is `5`. -/
example : qutritComplexWitness 1 = 5 := by
  simp [qutritComplexWitness]

/-- Known answer: the last fiducial entry has squared modulus `25`. -/
example : Complex.normSq (qutritComplexWitness 2) = 25 := by
  norm_num [qutritComplexWitness, Complex.normSq_apply]

/-- Known answer: the clock phase has real part `-1/2`. -/
example : qutritCubeRoot.re = -1 / 2 := by
  norm_num [qutritCubeRoot]

end Coelestis.QuantumInformation
