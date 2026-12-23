import Coelestis.CondensedMatter.BetheAnsatzEigenvector

/-! CD-04 · Tests for the Bethe ansatz eigenvector assembly: known values of the pair numerator
and of the one-magnon energy, and non-vacuity witnesses on the ring of `L = 4` sites — one magnon
with `z = i` and two magnons with `z = (1, i)` — where the hypotheses of the headline hold and the
sector state is nonzero. -/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

open Complex

/-- Known answer: `N(1, i) = 1 + i - 2 = i - 1`. -/
private theorem bethePairNumerator_one_I : bethePairNumerator 1 I = I - 1 := by
  simp [bethePairNumerator]
  ring

/-- Known answer: the one-magnon energy at `k = π/2` (`z = i`) is `(J/2)(i + i⁻¹ - 2) = -J`. -/
private theorem bethe_one_magnon_energy_I (J : ℝ) :
    (J : ℂ) / 2 * (∑ j : Fin 1, (![I] j + (![I] j)⁻¹ - 2)) = -J := by
  simp [Complex.inv_I]

/-- `z = i` solves the one-magnon Bethe equation `z^4 = 1` on four sites. -/
private theorem bethe_equations_one_magnon_I : betheEquationsMul 4 ![I] := by
  intro j
  fin_cases j
  simp [Complex.I_pow_four]

/-- `z = (1, i)` solves the two-magnon Bethe equations on four sites. -/
private theorem bethe_equations_two_magnon_one_I : betheEquationsMul 4 ![1, I] := by
  have h0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  intro j
  fin_cases j
  · simp [h0, bethePairNumerator]
    ring
  · simp [h1, bethePairNumerator, Complex.I_pow_four]
    ring

/-- The pair numerators of `z = (1, i)` do not vanish, so the scattering-phase form applies. -/
private theorem bethe_pair_numerators_one_I_ne_zero :
    ∀ j k : Fin 2, j ≠ k → bethePairNumerator (![1, I] j) (![1, I] k) ≠ 0 := by
  intro j k hjk
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · simp [bethePairNumerator, sub_eq_zero, Complex.ext_iff]
  · simp [bethePairNumerator, Complex.ext_iff]
  · exact absurd rfl hjk

/-- The configuration of four sites with one down spin at site 0. -/
private def betheTestOneDown : Fin 4 → Bool := fun i => decide (i = 0)

/-- The configuration of four sites with down spins at sites 0 and 1. -/
private def betheTestTwoDown : Fin 4 → Bool := fun i => decide (i = 0 ∨ i = 1)

/-- Non-vacuity, one magnon: the sector state is `1` at the configuration `↓↑↑↑`. -/
private theorem bethe_one_magnon_state_value :
    xxxSectorState (betheBulkWave ![I] (betheScatteringAmplitude ![I])) betheTestOneDown = 1 := by
  rw [xxx_sector_state_chart _ _ ![0] (fun a b hab => absurd hab (by fin_cases a; fin_cases b; decide))
    (fun k => by fin_cases k; simp) (fun k => by fin_cases k; simp)
    (fun i => by fin_cases i <;> simp [betheTestOneDown])]
  have hpairs : betheOrderedPairs 1 = ∅ := by decide
  simp [betheBulkWave, betheBulkMonomial, betheScatteringAmplitude, hpairs]

/-- Non-vacuity, two magnons: the sector state of `z = (1, i)` is `-2 ≠ 0` at `↓↓↑↑`. -/
private theorem bethe_two_magnon_state_value :
    xxxSectorState (betheBulkWave ![1, I] (betheScatteringAmplitude ![1, I])) betheTestTwoDown =
      -2 := by
  have hMono : StrictMono (![0, 1] : Fin 2 → ℤ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  rw [xxx_sector_state_chart _ _ ![0, 1] hMono (fun k => by fin_cases k <;> simp)
    (fun k => by fin_cases k <;> simp) (fun i => by fin_cases i <;> simp [betheTestTwoDown])]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hpairs : betheOrderedPairs 2 = {(0, 1)} := by decide
  simp only [betheBulkWave, betheBulkMonomial, betheScatteringAmplitude, hpairs, huniv]
  rw [Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, bethePairNumerator]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Non-vacuity of the headline: for one magnon with `z = i` on four sites, the sector state is
a nonzero eigenvector of the periodic XXX exchange with eigenvalue `-J`. -/
private theorem bethe_one_magnon_eigenvector_witness (J : ℝ) :
    xxxSectorState (L := 4) (betheBulkWave ![I] (betheScatteringAmplitude ![I])) ≠ 0 ∧
      ∀ s : Fin 4 → Bool,
        xxxPeriodicExchange (finRotate 4) J
            (xxxSectorState (betheBulkWave ![I] (betheScatteringAmplitude ![I]))) s =
          -J * xxxSectorState (betheBulkWave ![I] (betheScatteringAmplitude ![I])) s := by
  refine ⟨fun h => ?_, fun s => ?_⟩
  · have := congrFun h betheTestOneDown
    rw [bethe_one_magnon_state_value] at this
    exact one_ne_zero this
  · rw [bethe_ansatz_periodic_eigenvector 4 J ![I] (fun i => by fin_cases i; exact I_ne_zero)
      bethe_equations_one_magnon_I s, bethe_one_magnon_energy_I]

/-- Non-vacuity of the scattering-phase form: two magnons `z = (1, i)` on four sites give a
nonzero eigenvector with eigenvalue `(J/2)((1 + 1 - 2) + (i - i - 2)) = -J`. -/
private theorem bethe_two_magnon_eigenvector_witness (J : ℝ) :
    xxxSectorState (L := 4) (betheBulkWave ![1, I] (betheScatteringAmplitude ![1, I])) ≠ 0 ∧
      ∀ s : Fin 4 → Bool,
        xxxPeriodicExchange (finRotate 4) J
            (xxxSectorState (betheBulkWave ![1, I] (betheScatteringAmplitude ![1, I]))) s =
          (J : ℂ) / 2 * (∑ j, (![1, I] j + (![1, I] j)⁻¹ - 2)) *
            xxxSectorState (betheBulkWave ![1, I] (betheScatteringAmplitude ![1, I])) s := by
  refine ⟨fun h => ?_, fun s => ?_⟩
  · have := congrFun h betheTestTwoDown
    rw [bethe_two_magnon_state_value] at this
    norm_num at this
  · exact bethe_ansatz_periodic_eigenvector_of_bethe_equations 4 J ![1, I]
      (fun i => by fin_cases i <;> simp [I_ne_zero]) bethe_pair_numerators_one_I_ne_zero
      ((bethe_equations_mul_iff 4 ![1, I] bethe_pair_numerators_one_I_ne_zero).mp
        bethe_equations_two_magnon_one_I) s

end Coelestis.CondensedMatter
