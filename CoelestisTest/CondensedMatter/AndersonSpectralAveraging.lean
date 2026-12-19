import Coelestis.CondensedMatter.AndersonSpectralAveraging

/-! # CD-07 · Unit-width single-site resolvent kernel -/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.CondensedMatter

example : (∫ t : ℝ, (((-Complex.I) + (t : ℂ))⁻¹).im) = Real.pi := by
  exact (anderson_single_site_kernel_mass (-Complex.I) (by simp)).2

example : ((-Complex.I)⁻¹).im = 1 := by
  rw [Complex.inv_im, Complex.normSq_apply]
  norm_num

end Coelestis.CondensedMatter
