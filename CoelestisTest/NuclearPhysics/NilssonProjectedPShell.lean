import Coelestis.NuclearPhysics.NilssonProjectedPShell

/-! NP-17 · Exact projected oscillator and deformed and spherical p-shell spectra. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics Matrix

/-- Positive axial deformation raises the p_z oscillator energy by twice its strength. -/
example : nilssonPDeformedOscillator 1 2 2 = (9 / 2 : ℂ) := by
  rw [(nilsson_pQuadrupole_projection 1).2]
  norm_num [Matrix.diagonal_apply]

/-- With both couplings present, the inner levels split symmetrically by √6 about 5/2. -/
example : (nilssonPProjected 1 2 7).charpoly =
    (Polynomial.X - Polynomial.C (5 / 2 : ℂ)) ^ 2 *
    (Polynomial.X - Polynomial.C ((5 / 2 + Real.sqrt 6 : ℝ) : ℂ)) ^ 2 *
    (Polynomial.X - Polynomial.C ((5 / 2 - Real.sqrt 6 : ℝ) : ℂ)) ^ 2 := by
  have hNorm : nilssonPCircularNorm ^ 2 = (1 / 2 : ℝ) := by
    rw [nilssonPCircularNorm, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hGap : (((5 / 2 - 1 - 2 / 2 : ℝ) - (5 / 2 + 2 * 1)) / 2) ^ 2 +
      (2 * nilssonPCircularNorm) ^ 2 = 6 := by rw [mul_pow, hNorm]; norm_num
  have h := nilsson_pAxial_charpoly 1 2 7
  dsimp only at h
  rw [hGap] at h
  convert h using 1 <;> norm_num [nilssonPExtremeEnergy]

/-- Spherical spin–orbit splitting has the expected doublet and quartet. -/
example : (nilssonPProjected 0 2 7).charpoly =
    (Polynomial.X - Polynomial.C (7 / 2 : ℂ)) ^ 4 *
    (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) ^ 2 := by
  convert nilsson_pSpherical_charpoly 2 7 using 1 <;> norm_num

end CoelestisTest.NuclearPhysics
