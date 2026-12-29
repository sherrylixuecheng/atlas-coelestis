import Coelestis.SoftMatter.SphereCartesianTraction

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.SoftMatter

example : sphereCartesianTraction 2 3 (!![0, 1, 0; 1, 0, 0; 0, 0, 0])
    ![1, 0, 0] ![0, 1, 0] = 15 := by
  rw [(sphere_cartesian_traction _ _ _ _ _ (by norm_num)
    (by norm_num [dotProduct, Fin.sum_univ_three])).2]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

example : sphereCartesianVelocity 1 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    ![1, 0, 0] ![2, 0, 0] = 47 / 32 := by
  norm_num [sphereCartesianVelocity, sphereStrainA, sphereStrainB, dotProduct,
    Fin.sum_univ_three, show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq]

end Coelestis.SoftMatter
