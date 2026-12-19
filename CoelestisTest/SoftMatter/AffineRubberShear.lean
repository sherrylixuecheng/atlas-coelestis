import Coelestis.SoftMatter.AffineRubberShear

/-! Two equally weighted samples have transverse coordinates (1,1) and (−1,1).
They supply the two moments for the simple-shear formula at b²=3. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private noncomputable def weights (_ : Fin 2) : ℝ := 1 / 2
private def transverseX (i : Fin 2) : ℝ := if i = 0 then 1 else -1
private def transverseY (_ : Fin 2) : ℝ := 1

example : affineRubberShearEnergy weights transverseX transverseY 2 3 3 1 = 3 := by
  have h := affineRubberShearEnergy_eq weights transverseX transverseY 2 3 3 1 (by norm_num)
    (by norm_num [Fin.sum_univ_two, weights, transverseX, transverseY])
    (by norm_num [Fin.sum_univ_two, weights, transverseY])
  norm_num at h
  exact h

end Coelestis.SoftMatter
