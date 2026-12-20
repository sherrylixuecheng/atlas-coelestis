import Coelestis.CondensedMatter.HaldaneValleyIndex
import Coelestis.CondensedMatter.HaldaneDiracConeFlux

/-!
# CD-14 · Valley index as a difference of Dirac-cone fluxes

The two massive Dirac valley limits can be assembled algebraically once the
valley masses are nonzero.  Their oriented half-flux difference is exactly the
integer north-valley index already computed from the Haldane masses.  This is
the finite valley model bridge, without asserting the missing lattice
Berry-integral identification.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

 theorem haldane_dirac_valley_flux_difference (m c : ℝ)
    (hgap : m ^ 2 ≠ 27 * c ^ 2) :
    let mp := m + 3 * Real.sqrt 3 * c
    let mm := m - 3 * Real.sqrt 3 * c
    mp / (2 * |mp|) - mm / (2 * |mm|) =
      (haldaneNorthValleyIndex m c : ℝ) := by
  dsimp
  let mp : ℝ := m + 3 * Real.sqrt 3 * c
  let mm : ℝ := m - 3 * Real.sqrt 3 * c
  have hprod : mp * mm = m ^ 2 - 27 * c ^ 2 := by
    dsimp [mp, mm]
    have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hmp : mp ≠ 0 := by
    intro h
    have hz : m ^ 2 - 27 * c ^ 2 = 0 := by rw [← hprod, h]; ring
    exact (hgap (by linarith [hz]))
  have hmm : mm ≠ 0 := by
    intro h
    have hz : m ^ 2 - 27 * c ^ 2 = 0 := by rw [← hprod, h]; ring
    exact (hgap (by linarith [hz]))
  have hmp0 : m + 3 * Real.sqrt 3 * c ≠ 0 := by simpa [mp] using hmp
  have hmm0 : m - 3 * Real.sqrt 3 * c ≠ 0 := by simpa [mm] using hmm
  dsimp [haldaneNorthValleyIndex, mp, mm]
  change mp / (2 * |mp|) - mm / (2 * |mm|) =
      ↑((if 0 < mp then (1 : ℤ) else 0) -
        (if 0 < mm then 1 else 0))
  by_cases hp : 0 < mp
  · by_cases hm : 0 < mm
    · rw [abs_of_pos hp, abs_of_pos hm]
      simp [hp, hm]
      field_simp [hmp, hmm]
      ring
    · have hm' : mm < 0 := lt_of_le_of_ne (le_of_not_gt hm) hmm
      rw [abs_of_pos hp, abs_of_neg hm']
      simp [hp, hm, hm']
      field_simp [hmp, hmm]
      ring
  · have hp' : mp < 0 := lt_of_le_of_ne (le_of_not_gt hp) hmp
    by_cases hm : 0 < mm
    · rw [abs_of_neg hp', abs_of_pos hm]
      simp [hp, hp', hm]
      field_simp [hmp, hmm]
      ring
    · have hm' : mm < 0 := lt_of_le_of_ne (le_of_not_gt hm) hmm
      rw [abs_of_neg hp', abs_of_neg hm']
      simp [hp, hp', hm, hm']
      field_simp [hmp, hmm]
      ring

end Coelestis.CondensedMatter
