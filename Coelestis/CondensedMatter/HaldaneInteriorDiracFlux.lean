import Coelestis.CondensedMatter.HaldaneDiracValleyAssembly

/-!
# CD-14 · Interior Haldane valley flux sign

For a gapped point inside the opposite-mass region, the two massive Dirac
valleys have opposite signs.  Their oriented total-flux difference is therefore
one half of the signed valley index, and the corresponding Berry flux is
`± π`.  This is the explicit finite-valley interior result.  Identifying this
continuum valley flux with the full lattice Berry integral remains a separate
refinement statement.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

 theorem haldane_interior_dirac_flux_sign (m c : ℝ)
    (hgap : m ^ 2 ≠ 27 * c ^ 2) (hin : m ^ 2 < 27 * c ^ 2)
    (hc : c ≠ 0) :
    Real.pi * ((m + 3 * Real.sqrt 3 * c) /
        (2 * |m + 3 * Real.sqrt 3 * c|) -
      (m - 3 * Real.sqrt 3 * c) /
        (2 * |m - 3 * Real.sqrt 3 * c|)) =
      Real.pi * (if 0 < c then (1 : ℝ) else -1) := by
  have hidx := haldane_north_valley_index m c hgap
  have hsign : (haldaneNorthValleyIndex m c : ℝ) =
      (if 0 < c then (1 : ℝ) else -1) := by
    rw [hidx]
    by_cases hcp : 0 < c
    · simp [hin, hcp]
    · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc
      simp [hin, hcp, hcn]
  have hflux := haldane_dirac_valley_flux_difference m c hgap
  rw [hflux, hsign]

end Coelestis.CondensedMatter
