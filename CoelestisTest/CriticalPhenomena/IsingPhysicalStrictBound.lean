import Coelestis.CriticalPhenomena.IsingPhysicalStrictBound

open Coelestis.CriticalPhenomena

/-! Tests for CP-69: uniform strict bound for finite sections of the ordered Ising symbol. -/

/-- The nonzero-mode lemma at the concrete coupling `k = 1/2`: some nonzero Fourier mode
of the symbol survives. -/
example := ising_physical_nonzero_mode (k := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

/-- Headline bound at `k = 1/2`, evaluated on the concrete section `S = {0}`. -/
example : ∃ δ : ℝ, 0 < δ ∧
    0 < (isingPhysicalSection (1 / 2) ({0} : Finset ℤ)).det.re ∧
    ‖(isingPhysicalSection (1 / 2) ({0} : Finset ℤ)).det‖ ^ 2 ≤ Real.exp (-δ) := by
  obtain ⟨δ, hδ, hb⟩ := ising_physical_uniform_bound (k := 1 / 2)
    (by norm_num) (by norm_num)
  exact ⟨δ, hδ, hb {0} (Finset.singleton_nonempty 0)⟩

/-- Consequence: every nonempty section at `k = 1/2` has determinant of modulus below one. -/
example (S : Finset ℤ) (hS : S.Nonempty) :
    ‖(isingPhysicalSection (1/2) S).det‖ ^ 2 < 1 := by
  obtain ⟨δ, hd, hb⟩ := ising_physical_uniform_bound (k := 1/2) (by norm_num) (by norm_num)
  exact (hb S hS).2.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))

/-- Known answer: at zero coupling every section is the identity, determinant one. -/
example (S : Finset ℤ) : (isingPhysicalSection 0 S).det = 1 := by
  rw [ising_physical_section_zero, Matrix.det_one]
