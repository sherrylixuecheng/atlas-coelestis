import Coelestis.CriticalPhenomena.IsingKaufmanBlock

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : Module.End.HasEigenvalue (isingKaufmanBlock criticalCoupling 0).mulVecLin 1 := by
  rw [ising_kaufman_block_eigenvalue_iff _ _ criticalCoupling_pos,
    (onsagerDispersion_zeroMomentum_eq_zero_iff _ criticalCoupling_pos).mpr
      sinh_two_mul_criticalCoupling]
  simp

example : (isingKaufmanBlock criticalCoupling (1 / 2)).trace = 6 := by
  rw [ising_kaufman_block_trace _ _ criticalCoupling_pos, onsagerDispersion,
    sinh_two_mul_criticalCoupling, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi,
    Real.cosh_arcosh (by norm_num)]
  norm_num

end Coelestis.CriticalPhenomena
