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

-- ==== appended: R-QI56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
# Tests for the complex qutrit Clifford group (QI-56)

Witness: the identity element `(0, 0, I)` of the enumeration is a complex Clifford unitary, so the
hypothesis `IsQutritClifford` of the completeness and stabilizer theorems can hold. The stabilizer
theorem is applied to it, and the injectivity theorem separates the shift `(1, 0, I)` from the
identity. Known answers: the identity element is the identity matrix, the shift moves `e₀` to
`e₁`, the clock multiplies `e₁` by `ω`, and the ring map sends the vendored `ω` to `qutritCubeRoot`.
-/

namespace Coelestis.QuantumInformation

open WeylMagicFrontier WeylMagicFrontier.Pillar1

/-- The identity element `(0, 0, I)` belongs to the enumeration. -/
theorem qi56TestIdMem : (⟨0, 0, ⟨1, 0, 0, 1⟩⟩ : PCliff3) ∈ allPCliff3 :=
  (mem_allPCliff3_iff 0 0 1 0 0 1).1 (by decide)

/-- The shift element `(1, 0, I)` belongs to the enumeration. -/
theorem qi56TestShiftMem : (⟨1, 0, ⟨1, 0, 0, 1⟩⟩ : PCliff3) ∈ allPCliff3 :=
  (mem_allPCliff3_iff 1 0 1 0 0 1).1 (by decide)

/-- Witness: the rescaled identity element is a complex Clifford unitary. -/
theorem qi56TestIdClifford :
    IsQutritClifford ((((Real.sqrt (metaScale (⟨0, 0, ⟨1, 0, 0, 1⟩⟩ : PCliff3).F : ℝ))⁻¹ : ℝ) : ℂ) •
      pcliff3Matrix ⟨0, 0, ⟨1, 0, 0, 1⟩⟩) :=
  pcliff3Matrix_clifford ⟨0, 0, ⟨1, 0, 0, 1⟩⟩ qi56TestIdMem

/-- Through the stabilizer theorem: the identity element has the witness as eigenvector. -/
example : ∃ ev : ℂ,
    ((((Real.sqrt (metaScale (⟨0, 0, ⟨1, 0, 0, 1⟩⟩ : PCliff3).F : ℝ))⁻¹ : ℝ) : ℂ) •
      pcliff3Matrix ⟨0, 0, ⟨1, 0, 0, 1⟩⟩).mulVec qutritComplexWitness =
        ev • qutritComplexWitness :=
  (qutrit_clifford_stabilizer_v345 _ qi56TestIdClifford).2
    ⟨⟨0, 0, ⟨1, 0, 0, 1⟩⟩, by simp [diagPhaseGroup], _, rfl⟩

/-- Through completeness: the rescaled identity is a multiple of an enumerated element. -/
example : ∃ g ∈ allPCliff3, ∃ κ : ℂ,
    ((((Real.sqrt (metaScale (⟨0, 0, ⟨1, 0, 0, 1⟩⟩ : PCliff3).F : ℝ))⁻¹ : ℝ) : ℂ) •
      pcliff3Matrix ⟨0, 0, ⟨1, 0, 0, 1⟩⟩) = κ • pcliff3Matrix g :=
  qutrit_clifford_complete _ qi56TestIdClifford

/-- Through injectivity: the shift is not a multiple of the identity element. -/
example (κ : ℂ) :
    pcliff3Matrix ⟨1, 0, ⟨1, 0, 0, 1⟩⟩ ≠ κ • pcliff3Matrix ⟨0, 0, ⟨1, 0, 0, 1⟩⟩ := by
  intro h
  have := pcliff3Matrix_proj_injective qi56TestShiftMem qi56TestIdMem h
  simp at this

/-- Known answer: the identity element of the enumeration is the identity matrix. -/
example : pcliff3Matrix ⟨0, 0, ⟨1, 0, 0, 1⟩⟩ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pcliff3Matrix, qutritWeyl, qutritMetaplectic, metaEntry, Matrix.mul_apply,
      zeta12ToComplex, Zeta12.powOmega, Zeta12.zero]

/-- Known answer: the shift `X = W(1,0)` sends `e₀` to `e₁`. -/
example : qutritWeyl 1 0 1 0 = 1 := by simp [qutritWeyl]

/-- Known answer: the clock `Z = W(0,1)` multiplies `e₁` by `ω`. -/
example : qutritWeyl 0 1 1 1 = qutritCubeRoot := by simp [qutritWeyl]

/-- Known answer: the ring map sends the vendored `ω` to `qutritCubeRoot`. -/
example : zeta12ToComplex Zeta12.omega = qutritCubeRoot := by
  simp [zeta12ToComplex, Zeta12.omega]

end Coelestis.QuantumInformation
