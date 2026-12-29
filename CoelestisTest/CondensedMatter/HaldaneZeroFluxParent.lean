import Coelestis.CondensedMatter.HaldaneZeroFluxParent

/-! CD-14 · Nonzero local phases at zero cell flux and both occupied-band Chern signs. -/

namespace Coelestis.CondensedMatter

example : haldanePeierlsCellPieces 1 = (-3, 1, 1, 1) := by
  simpa using (haldane_peierls_primitive_flux 1).1

example : haldanePeierlsCellFlux (Real.pi / 2) = 0 ∧
    haldanePeierlsOccupiedChern 0 1 (Real.pi / 2) = 1 := by
  have hgap : (0 : ℝ) ^ 2 ≠ 27 * (1 * Real.sin (Real.pi / 2)) ^ 2 := by
    norm_num [Real.sin_pi_div_two]
  have h := haldane_peierls_zero_flux_chern 0 1 (Real.pi / 2) hgap
  norm_num [Real.sin_pi_div_two] at h
  exact h

example : haldanePeierlsCellFlux (-(Real.pi / 2)) = 0 ∧
    haldanePeierlsOccupiedChern 0 1 (-(Real.pi / 2)) = -1 := by
  have hgap : (0 : ℝ) ^ 2 ≠ 27 * (1 * Real.sin (-(Real.pi / 2))) ^ 2 := by
    norm_num [Real.sin_neg, Real.sin_pi_div_two]
  have h := haldane_peierls_zero_flux_chern 0 1 (-(Real.pi / 2)) hgap
  norm_num [Real.sin_neg, Real.sin_pi_div_two] at h
  exact h

end Coelestis.CondensedMatter
