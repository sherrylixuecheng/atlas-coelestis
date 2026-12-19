import Coelestis.ParticlePhysics.ScalarPartonScaling

open Coelestis.ParticlePhysics
namespace CoelestisTest.ParticlePhysics.ScalarScaling

private def beam (t z : ℝ) : Fin 1 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => t) ![0, 0, z]

example :
    (4 : ℝ) • scalarPartonNumerator (fun i => (1/2) * beam 1 1 i)
      (fun i => (1/2) * beam 1 1 i + beam 0 (-1) i) =
      transverseDISTensor (beam 1 1) (beam 0 (-1)) 0 2 := by
  have h := scalar_parton_tensor_decomposition (beam 1 1) (beam 0 (-1)) (1/2) (fun _ => 4)
  norm_num [disDot, beam, minkowskiMatrix.as_diagonal, Fintype.sum_sum_type,
    Fin.sum_univ_succ, Matrix.diagonal_apply] at h ⊢
  exact h

example (P q : Fin 1 ⊕ Fin 3 → ℝ) :
    transverseDISTensor P q 2 2 ≠ transverseDISTensor P q 0 2 := by
  intro h
  have := dis_first_coefficient_unique P q 2 2 0 2 h
  norm_num at this

end CoelestisTest.ParticlePhysics.ScalarScaling
