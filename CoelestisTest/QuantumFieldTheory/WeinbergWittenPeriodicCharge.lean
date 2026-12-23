import Coelestis.QuantumFieldTheory.WeinbergWittenPeriodicCharge

/-! Finite periodic charge witness for QF-22. -/

open MeasureTheory
open scoped ComplexConjugate
namespace Coelestis.QuantumFieldTheory

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

example :
    (∫ x : AddCircle (1 : ℝ), AddCircle.fourier 0 x * conj (AddCircle.fourier 0 x)
      ∂AddCircle.haarAddCircle) = 1 := by
  simpa using periodic_charge_phase_integral (T := 1) 0 0

example :
    (∫ x : AddCircle (1 : ℝ), AddCircle.fourier 1 x * conj (AddCircle.fourier 0 x)
      ∂AddCircle.haarAddCircle) = 0 := by
  simpa using periodic_charge_phase_integral (T := 1) 0 1

/-- Orthogonality of distinct non-zero modes: `∫ e₋₃ · conj e₂ = 0`. -/
example :
    (∫ x : AddCircle (1 : ℝ), AddCircle.fourier (-3) x * conj (AddCircle.fourier 2 x)
      ∂AddCircle.haarAddCircle) = 0 := by
  simpa using periodic_charge_phase_integral (T := 1) 2 (-3)

/-- Two-mode normalized packet on modes `{-1, 2}` with amplitudes `3/5` and `4i/5`
and a non-diagonal current `J i j = 7 + (i - j)`: the integrated charge is the
diagonal value `7`. -/
example :
    (∫ x : AddCircle (1 : ℝ), ∑ i ∈ ({-1, 2} : Finset ℤ), ∑ j ∈ ({-1, 2} : Finset ℤ),
      (conj ((fun k : ℤ => if k = -1 then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ) * Complex.I) i) *
        (fun k : ℤ => if k = -1 then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ) * Complex.I) j *
        (7 + ((i - j : ℤ) : ℂ))) *
      (AddCircle.fourier j x * conj (AddCircle.fourier i x)) ∂AddCircle.haarAddCircle) = 7 := by
  apply periodic_normalized_packet_charge
  · intro i _
    simp
  · rw [Finset.sum_pair (by norm_num)]
    simp only [show (2 : ℤ) ≠ -1 by norm_num, if_true, if_false, eq_self_iff_true, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(16 / 25 : ℂ)) * Complex.I_sq

end Coelestis.QuantumFieldTheory
