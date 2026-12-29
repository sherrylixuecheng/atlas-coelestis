import Coelestis.Microstructure.AllenCahnIntervalAbsoluteSine

/-! MK-14 · A nonzero conjugate pair reconstructs a real sine profile. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ComplexConjugate

example : ∃ U : C(AddCircle (2 : ℝ), ℂ),
    AddCircle.fourierCoeff U 1 = -Complex.I ∧ U 0 = 0 := by
  let c := fun k : ℤ => if k = 1 then -Complex.I else if k = -1 then Complex.I else 0
  have hSum : Summable (fun k => ‖c k‖) := by
    apply summable_of_ne_finset_zero (s := ({1, -1} : Finset ℤ))
    intro k hk
    have hk1 : k ≠ 1 := fun he => hk (by simp [he])
    have hk2 : k ≠ -1 := fun he => hk (by simp [he])
    simp [c, hk1, hk2]
  have hOdd (k : ℤ) : c (-k) = -c k := by
    by_cases h1 : k = 1
    · subst k
      norm_num [c]
    by_cases h2 : k = -1
    · subst k
      norm_num [c]
    have h3 : -k ≠ 1 := by omega
    have h4 : -k ≠ -1 := by omega
    simp [c, h1, h2, h3, h4]
  have hReal (k : ℤ) : conj (c k) = -c k := by
    by_cases h1 : k = 1 <;> by_cases h2 : k = -1 <;> simp [c, h1, h2]
  obtain ⟨U, hCoeff, hOddU, _⟩ :=
    allenCahn_interval_absolute_sine_reconstruction c hSum hOdd hReal
  refine ⟨U, ?_, ?_⟩
  · simpa [c] using congrFun hCoeff (1 : ℤ)
  · apply CharZero.eq_neg_self_iff.mp
    simpa only [neg_zero] using hOddU 0

end Coelestis.Microstructure
