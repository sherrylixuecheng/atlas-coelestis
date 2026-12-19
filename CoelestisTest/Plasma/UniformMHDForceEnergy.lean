import Coelestis.Plasma.UniformMHDForceEnergy

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Matrix
open scoped Matrix

example :
    dotProduct ![1, 0, 0] (uniformMHDModeStiffness 1 0 ![0, 0, 1] ![0, 0, 2] ![1, 0, 0]) = 4 := by
  rw [uniform_mhd_transverse_mode_energy]
  · norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

example : uniformMHDModeMagnetic ![1, 0, 0] ![1, 0, 0] ![1, 0, 0] = 0 := by
  simp [uniformMHDModeMagnetic, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

end CoelestisTest.Plasma
