import Coelestis.CondensedMatter.BetheTwoMagnonNonvanishing

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example :
    xxxSectorState (L := 4)
      (betheBulkWave ![1, -1] (betheScatteringAmplitude ![1, -1])) ≠ 0 :=
  bethe_two_magnon_state_ne_zero (by decide) ![1, -1] (by norm_num)

private theorem bethe_adjacent_and_separated_amplitudes :
    betheBulkWave ![1, -1] (betheScatteringAmplitude ![1, -1]) ![0, 1] = 0 ∧
      betheBulkWave ![1, -1] (betheScatteringAmplitude ![1, -1]) ![0, 2] = -4 := by
  have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hPairs : betheOrderedPairs 2 = {(0, 1)} := by decide
  constructor <;>
    simp only [betheBulkWave, betheBulkMonomial, betheScatteringAmplitude, hPairs, hPerm] <;>
    rw [Finset.sum_pair (by decide)] <;>
    norm_num [Fin.prod_univ_two, bethePairNumerator]

/-- On two sites the roots `(1, -1)` are distinct and nonzero and solve the multiplicative
Bethe equations, but the product state vanishes at the only two-down-spin configuration. -/
theorem bethe_two_magnon_two_site_counterexample :
    (∀ j : Fin 2, (![1, -1] : Fin 2 → ℂ) j ≠ 0) ∧
      Function.Injective (![1, -1] : Fin 2 → ℂ) ∧
      betheEquationsMul 2 ![1, -1] ∧
      xxxSectorState (L := 2)
        (betheBulkWave ![1, -1] (betheScatteringAmplitude ![1, -1])) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  · have hEraseZero : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have hEraseOne : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    intro j
    fin_cases j <;> norm_num [hEraseZero, hEraseOne, bethePairNumerator]
  · funext s
    by_cases hCard : (xxxDownSites s).card = 2
    · have hAll : xxxDownSites s = Finset.univ :=
        (xxxDownSites s).card_eq_iff_eq_univ.mp (by simpa using hCard)
      have hDown (i : Fin 2) : s i = true := by
        have hi : i ∈ xxxDownSites s := hAll.symm ▸ Finset.mem_univ i
        simpa [xxxDownSites] using hi
      have hMono : StrictMono (![0, 1] : Fin 2 → ℤ) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      rw [xxx_sector_state_chart _ s ![0, 1] hMono
        (fun k => by fin_cases k <;> decide) (fun k => by fin_cases k <;> decide)
        (fun i => ⟨fun _ => ⟨i, by fin_cases i <;> rfl⟩, fun _ => hDown i⟩)]
      exact bethe_adjacent_and_separated_amplitudes.1
    · simp [xxxSectorState, hCard]

end Coelestis.CondensedMatter
