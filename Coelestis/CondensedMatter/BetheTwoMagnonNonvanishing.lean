import Coelestis.CondensedMatter.BetheAnsatzEigenvector

/-!
# CD-04 · Nonvanishing of two-magnon product Bethe states

On a ring of at least three sites, two distinct quasi-momenta give a nonzero
two-magnon product state. The two spin configurations with down spins at
`(0, 1)` and `(0, 2)` cannot both have zero amplitudes. The multiplicative
Bethe equations are separately required by CD-57 to turn this state into
an eigenvector. This argument concerns the two-magnon sector.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- A finite-ring product Bethe state with two distinct quasi-momenta is nonzero. -/
theorem bethe_two_magnon_state_ne_zero {L : ℕ} (hL : 3 ≤ L) (z : Fin 2 → ℂ)
    (hDistinct : z 0 ≠ z 1) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 := by
  intro hZero
  have hChart (n : ℕ) (hpos : 0 < n) (hn : n < L) :
      betheBulkWave z (betheScatteringAmplitude z) ![0, (n : ℤ)] = 0 := by
    let s : Fin L → Bool := fun i => decide ((i : ℕ) = 0 ∨ (i : ℕ) = n)
    have hMono : StrictMono (![0, (n : ℤ)] : Fin 2 → ℤ) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hSites (i : Fin L) :
        s i = true ↔ ∃ k : Fin 2, (![0, (n : ℤ)] : Fin 2 → ℤ) k = ((i : ℕ) : ℤ) := by
      change decide ((i : ℕ) = 0 ∨ (i : ℕ) = n) = true ↔ _
      rw [decide_eq_true_eq, Fin.exists_fin_two]
      constructor
      · rintro (hi | hi)
        · left
          simp [hi]
        · right
          simp [hi]
      · rintro (hi | hi)
        · left
          have h : (0 : ℤ) = ((i : ℕ) : ℤ) := hi
          omega
        · right
          have h : (n : ℤ) = ((i : ℕ) : ℤ) := hi
          omega
    have hEval := xxx_sector_state_chart (betheBulkWave z (betheScatteringAmplitude z)) s ![0, (n : ℤ)] hMono
      (fun k => by fin_cases k <;> simp) (fun k => by fin_cases k <;> simp <;> omega) hSites
    simpa [hZero] using hEval.symm
  have hPair (n : ℕ) :
      betheBulkWave z (betheScatteringAmplitude z) ![0, (n : ℤ)] =
        bethePairNumerator (z 0) (z 1) * z 1 ^ n -
          bethePairNumerator (z 1) (z 0) * z 0 ^ n := by
    have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have hPairs : betheOrderedPairs 2 = {(0, 1)} := by decide
    simp only [betheBulkWave, betheBulkMonomial, betheScatteringAmplitude, hPairs, hPerm]
    rw [Finset.sum_pair (by decide)]
    simp [Fin.prod_univ_two, sub_eq_add_neg]
  have hFirst := hChart 1 (by decide) (by omega)
  have hSecond := hChart 2 (by decide) (by omega)
  rw [hPair, pow_one, pow_one] at hFirst
  rw [hPair] at hSecond
  have hFactor : (z 1 - z 0) * (1 + z 0 * z 1) = 0 := by
    unfold bethePairNumerator at hFirst
    linear_combination hFirst
  have hProduct : 1 + z 0 * z 1 = 0 :=
    (mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hDistinct.symm)
  have hFactor₂ : (z 1 - z 0) * (2 * z 0 * z 1) = 0 := by
    unfold bethePairNumerator at hSecond
    linear_combination (z 1 ^ 2 - z 0 ^ 2) * hProduct - hSecond
  have hProductZero := (mul_eq_zero.mp hFactor₂).resolve_left (sub_ne_zero.mpr hDistinct.symm)
  have hImpossible : (2 : ℂ) = 0 := by
    linear_combination 2 * hProduct - hProductZero
  norm_num at hImpossible

end Coelestis.CondensedMatter
