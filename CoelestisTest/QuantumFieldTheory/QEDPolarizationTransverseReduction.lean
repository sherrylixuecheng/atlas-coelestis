import Coelestis.QuantumFieldTheory.QEDPolarizationTransverseReduction

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private def testMomentum : Lorentz.Vector :=
  ⟨Sum.elim (fun _ => 0) (fun _ => 1)⟩

example :
    (0 : Fin 3) ≠ 1 ∧
      testMomentum (Sum.inr 0) * testMomentum (Sum.inr 1) ≠ 0 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 := by
  norm_num [testMomentum]

example : qedOffDiagonalTrace 0 1 0 testMomentum (1 / 2) = -2 := by
  rw [qed_offDiagonal_trace (by decide : (0 : Fin 3) ≠ 1)]
  norm_num [testMomentum, Lorentz.Vector.zero_apply]

example : qedEuclideanOffDiagonalScalar 0 1 testMomentum (1 / 2) 1 0 = 0 := by
  simp [qedEuclideanOffDiagonalScalar, qedEuclideanOffDiagonalComponent]

example : qedEuclideanOffDiagonalScalar 0 1 testMomentum (1 / 2) 1 1 =
    (Real.log 2 - 1 / 2) / (8 * Real.pi ^ 2) := by
  rw [qed_euclidean_offDiagonal_scalar (by decide : (0 : Fin 3) ≠ 1)
    testMomentum (by norm_num [testMomentum]) (1 / 2) (by norm_num) (by norm_num),
    qed_radial_polarization_eval (by norm_num) (by norm_num)]
  norm_num
  field_simp [Real.pi_ne_zero]
  ring

end Coelestis.QuantumFieldTheory
