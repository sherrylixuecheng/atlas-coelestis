import Coelestis.NuclearPhysics.BetheBlochHardRecoil

/-! A finite-mass projectile and an electron at the attainable nonzero recoil endpoint. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics
open scoped Lorentz.Vector Interval

example : betheFreeRecoilMax 3 1 5 = 8 / 5 := by
  norm_num [betheFreeRecoilMax]

private noncomputable def testIncomingProjectile : Lorentz.Vector := labFourVector 5 0 0 4
private noncomputable def testIncomingElectron : Lorentz.Vector := labFourVector 1 0 0 0
private noncomputable def testOutgoingElectron : Lorentz.Vector := labFourVector (13 / 5) 0 0 (12 / 5)
private noncomputable def testOutgoingProjectile : Lorentz.Vector := labFourVector (17 / 5) 0 0 (8 / 5)

example :
    ⟪testOutgoingElectron, testOutgoingElectron⟫ₘ = 1 ∧
      ⟪testOutgoingProjectile, testOutgoingProjectile⟫ₘ = 9 ∧
      (3 : ℝ) ≤ 17 / 5 := by
  norm_num [testOutgoingElectron, testOutgoingProjectile, lab_four_vector_minkowski]

example :
    elasticTargetSpinAverage 1 1 0 testIncomingElectron testOutgoingElectron
      (testIncomingProjectile + (testIncomingProjectile + testIncomingElectron - testOutgoingElectron))
      (testIncomingProjectile + (testIncomingProjectile + testIncomingElectron - testOutgoingElectron))
      (elasticMassiveSpinors 1 testIncomingElectron) (elasticMassiveSpinors 1 testOutgoingElectron) =
      (784 / 5 : ℂ) := by
  have hu := elastic_massive_spinors_complete 1 testIncomingElectron (by norm_num)
    (by norm_num [testIncomingElectron, labFourVector])
    (by norm_num [testIncomingElectron, lab_four_vector_minkowski])
  have hv := elastic_massive_spinors_complete 1 testOutgoingElectron (by norm_num)
    (by norm_num [testOutgoingElectron, labFourVector])
    (by norm_num [testOutgoingElectron, lab_four_vector_minkowski])
  have hp' : ⟪testIncomingProjectile + testIncomingElectron - testOutgoingElectron,
      testIncomingProjectile + testIncomingElectron - testOutgoingElectron⟫ₘ = (3 : ℝ) ^ 2 := by
    rw [elastic_recoil_minkowski_sq testIncomingProjectile testOutgoingElectron testIncomingElectron]
    norm_num [testIncomingProjectile, testIncomingElectron, testOutgoingElectron,
      lab_four_vector_minkowski]
  rw [bethe_free_electron_spin_numerator testIncomingProjectile testIncomingElectron testOutgoingElectron
    3 1 5 (8 / 5) _ _ (by norm_num) (by norm_num)
    (by norm_num [testIncomingProjectile, lab_four_vector_minkowski])
    (by norm_num [testIncomingElectron, lab_four_vector_minkowski])
    (by norm_num [testOutgoingElectron, lab_four_vector_minkowski]) hp'
    (by norm_num [testIncomingElectron, testIncomingProjectile, lab_four_vector_minkowski])
    (by norm_num [testIncomingElectron, testOutgoingElectron, lab_four_vector_minkowski]) hu hv]
  norm_num

example : (1 : ℝ) * betheExactHardTransfer 2 3 1 5 1 = 31 / 50 := by
  norm_num [betheExactHardTransfer]

end CoelestisTest.NuclearPhysics
