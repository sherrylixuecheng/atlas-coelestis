import CoelestisStatements.AdvancedQuantum.LandauLevels

/-!
# QA-42 · Square-integrable states at every planar Landau energy

For a spinless particle with positive charge and mass in a positive uniform field, use
the symmetric gauge from QA-37. The antiholomorphic Gaussian monomials
`(x - iy)^n exp(-eB (x^2 + y^2)/(4ħ))` solve the pointwise equation at energy
`ħ(eB/m)(n + 1/2)`. The lowering operator differentiates the monomial, the
raising operator multiplies by `x - iy`, and QA-37 gives the Hamiltonian factorization.
Their norms coincide with those of the holomorphic Gaussian monomials in QA-37.
Positive mass, charge and field are assumed physically (the pointwise identity also holds
formally for totalized division at zero mass). The operator domain, spectral completeness
and torus multiplicities are separate questions.
-/

open Complex Constants

namespace Coelestis.AdvancedQuantum

/-- One symmetric-gauge wave function at cyclotron index `n`. -/
noncomputable def landauExcitedState (e B : ℝ) (n : ℕ) (x y : ℝ) : ℂ :=
  ((x : ℂ) - I * y) ^ n *
    (Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) : ℂ)

/-- The symmetric-gauge pointwise Hamiltonian equation at every Landau energy. -/
theorem magneticHamiltonian_landauExcitedState (m e B : ℝ) (hCharge : 0 < e)
    (hField : 0 < B) (n : ℕ) (x y : ℝ) :
    magneticHamiltonian (1 / 2) m e B (landauExcitedState e B n) x y =
      landauLevel m e B n * landauExcitedState e B n x y := by
  sorry

/-- Each state is square integrable with respect to planar Lebesgue measure. -/
theorem landauExcitedState_memLp (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) :
    MeasureTheory.MemLp (Function.uncurry (landauExcitedState e B n)) 2
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
  sorry

/-- Every explicit state represents a nonzero class in planar `L²`. -/
theorem landauExcitedState_toLp_ne_zero (e B : ℝ) (hCharge : 0 < e) (hField : 0 < B) (n : ℕ) :
    (landauExcitedState_memLp e B hCharge hField n).toLp
      (Function.uncurry (landauExcitedState e B n)) ≠ 0 := by
  sorry

end Coelestis.AdvancedQuantum
